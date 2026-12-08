import Mathlib
open PowerSeries

namespace HardinNx2   -- reusable n X 2 framework, generic in the local rule `ok`
abbrev Row := Bool × Bool          -- (column 0, column 1)

/-- W ok n p c = number of ways to put n more rows below a row c whose row above is p
(none = c is the top row), all rows from c down being locally valid. -/
def W (ok : Option Row → Row → Option Row → Bool) : ℕ → Option Row → Row → ℕ
  | 0, p, c => if ok p c none then 1 else 0
  | n + 1, p, c =>
      (if ok p c (some (false, false)) then W ok n (some c) (false, false) else 0) +
      (if ok p c (some (false, true)) then W ok n (some c) (false, true) else 0) +
      (if ok p c (some (true, false)) then W ok n (some c) (true, false) else 0) +
      (if ok p c (some (true, true)) then W ok n (some c) (true, true) else 0)

def rowAt {n : ℕ} (A : Fin n × Fin 2 → Bool) (i : ℕ) : Option Row :=
  if h : i < n then some (A (⟨i, h⟩, 0), A (⟨i, h⟩, 1)) else none

/-- Every row i satisfies `ok (row above) (row i) (row below)`; `top` is the row above row 0. -/
def locValid (ok : Option Row → Row → Option Row → Bool) (top : Option Row) {n : ℕ}
    (A : Fin n × Fin 2 → Bool) : Bool :=
  decide (∀ i : Fin n, ok (if (i : ℕ) = 0 then top else rowAt A ((i : ℕ) - 1))
    (A (i, 0), A (i, 1)) (rowAt A ((i : ℕ) + 1)) = true)

def rsum (f : Bool → ℕ) : Option Row → ℕ
  | none => 0
  | some (u, v) => f u + f v

/-- Local rule built from a neighbor weight g (cell value, neighbor value) and a per-cell test. -/
def okOf (g : Bool → Bool → ℕ) (rule : Bool → ℕ → Bool) (p : Option Row) (c : Row) (nx : Option Row) : Bool :=
  rule c.1 (rsum (g c.1) p + g c.1 c.2 + rsum (g c.1) nx) &&
  rule c.2 (rsum (g c.2) p + g c.2 c.1 + rsum (g c.2) nx)

/-- A297860: each cell has 2, 3 or 4 equal king neighbors. -/
def ok234 : Option Row → Row → Option Row → Bool :=
  okOf (fun x y => if y = x then 1 else 0) (fun _ k => decide (k = 2 ∨ k = 3 ∨ k = 4))
end HardinNx2

namespace OEIS297860

/-- Cells p, q of the n × 2 array are king-move neighbors: distinct, with row and column
indices each differing by at most 1 (Chebyshev distance 1). -/
def kingAdj {n : ℕ} (p q : Fin n × Fin 2) : Bool :=
  decide (p ≠ q ∧ (p.1 : ℕ) ≤ q.1 + 1 ∧ (q.1 : ℕ) ≤ p.1 + 1 ∧ (p.2 : ℕ) ≤ q.2 + 1 ∧ (q.2 : ℕ) ≤ p.2 + 1)

/-- Number of king-move neighbors of cell p whose value equals the value at p. -/
def sameNbrs {n : ℕ} (A : Fin n × Fin 2 → Bool) (p : Fin n × Fin 2) : ℕ :=
  (Finset.univ.filter (fun q => kingAdj p q = true ∧ A q = A p)).card

/-- Every element is equal to 2, 3 or 4 of its king-move adjacent elements. -/
def Valid {n : ℕ} (A : Fin n × Fin 2 → Bool) : Bool :=
  decide (∀ p, sameNbrs A p = 2 ∨ sameNbrs A p = 3 ∨ sameNbrs A p = 4)

/-- A297860(n): number of n × 2 0..1 arrays (false = 0, true = 1) with every element equal to
2, 3 or 4 king-move adjacent elements, with upper left element zero (offset 1). -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin n × Fin 2 → Bool =>
    (∀ h : 0 < n, A (⟨0, h⟩, 0) = false) ∧ Valid A = true)).card

end OEIS297860

namespace HardinNx2

theorem W_succ (ok : Option Row → Row → Option Row → Bool) (n : ℕ) (p : Option Row) (c : Row) :
    W ok (n + 1) p c = ∑ d : Row, if ok p c (some d) = true then W ok n (some c) d else 0 := by
  simp [W, Fintype.sum_prod_type, add_comm, add_assoc]

def tail {n : ℕ} (A : Fin (n+1) × Fin 2 → Bool) : Fin n × Fin 2 → Bool :=
  fun q => A (q.1.succ, q.2)

theorem rowAt_tail {n : ℕ} (A : Fin (n+1) × Fin 2 → Bool) (i : ℕ) :
    rowAt A (i+1) = rowAt (tail A) i := by
  by_cases h : i < n
  · simp [rowAt, h, Nat.succ_lt_succ h, tail, Fin.succ]
  · simp [rowAt, h, show ¬ i+1 < n+1 by omega]

theorem rowAt_zero {n : ℕ} (A : Fin (n+1) × Fin 2 → Bool) :
    rowAt A 0 = some (A (0,0), A (0,1)) := by simp [rowAt]

theorem rowAt_above {n : ℕ} (A : Fin (n+1) × Fin 2 → Bool) (i : Fin n) :
    rowAt A (i : ℕ) =
      if (i : ℕ) = 0 then some (A (0,0), A (0,1)) else rowAt (tail A) ((i : ℕ)-1) := by
  by_cases h : (i : ℕ) = 0
  · simp [h, rowAt_zero]
  · simp only [h, ↓reduceIte]
    conv_lhs => rw [show (i : ℕ) = ((i : ℕ)-1)+1 by omega]
    exact rowAt_tail A _

theorem locValid_tail {n : ℕ} (ok : Option Row → Row → Option Row → Bool)
    (top : Option Row) (A : Fin (n+1) × Fin 2 → Bool) :
    locValid ok top A = true ↔
      ok top (A (0,0), A (0,1)) (rowAt (tail A) 0) = true ∧
      locValid ok (some (A (0,0), A (0,1))) (tail A) = true := by
  simp only [locValid, decide_eq_true_eq, Fin.forall_fin_succ]
  simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, Nat.add_sub_cancel, rowAt_tail, rowAt_above]
  rfl


def cons {n : ℕ} (c : Row) (B : Fin n × Fin 2 → Bool) : Fin (n+1) × Fin 2 → Bool :=
  fun q => Fin.cases (if q.2 = 0 then c.1 else c.2) (fun i => B (i, q.2)) q.1

@[simp] theorem cons_zero {n : ℕ} (c : Row) (B : Fin n × Fin 2 → Bool) :
    (cons c B (0,0), cons c B (0,1)) = c := by simp [cons]

@[simp] theorem tail_cons {n : ℕ} (c : Row) (B : Fin n × Fin 2 → Bool) :
    tail (cons c B) = B := by rfl

@[simp] theorem cons_head_tail {n : ℕ} (A : Fin (n+1) × Fin 2 → Bool) :
    cons (A (0,0), A (0,1)) (tail A) = A := by
  funext ⟨i,j⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · fin_cases j <;> simp [cons]
  · rfl

def splitEquiv (n : ℕ) : (Fin (n+1) × Fin 2 → Bool) ≃ Row × (Fin n × Fin 2 → Bool) where
  toFun A := ((A (0,0), A (0,1)), tail A)
  invFun p := cons p.1 p.2
  left_inv := cons_head_tail
  right_inv := by intro ⟨c,B⟩; simp

theorem sum_split (n : ℕ) (f : (Fin (n+1) × Fin 2 → Bool) → ℕ) :
    ∑ A, f A = ∑ c : Row, ∑ B : Fin n × Fin 2 → Bool, f (cons c B) := by
  calc
    _ = ∑ p : Row × (Fin n × Fin 2 → Bool), f (cons p.1 p.2) :=
      Fintype.sum_equiv (splitEquiv n) _ _ (by intro A; simp [splitEquiv])
    _ = _ := Fintype.sum_prod_type _

theorem card_firstRow_split (ok : Option Row → Row → Option Row → Bool)
    (n : ℕ) (top : Option Row) (c : Row) :
    (Finset.univ.filter (fun A : Fin (n+1) × Fin 2 → Bool =>
      (A (0,0), A (0,1)) = c ∧ locValid ok top A = true)).card =
      ∑ B : Fin n × Fin 2 → Bool,
        if ok top c (rowAt B 0) = true ∧ locValid ok (some c) B = true then 1 else 0 := by
  classical
  rw [Finset.card_filter, sum_split]
  simp_rw [locValid_tail, cons_zero, tail_cons]
  simp only [ite_and]
  simp


theorem card_firstRow (ok : Option Row → Row → Option Row → Bool) (n : ℕ)
    (top : Option Row) (c : Row) :
    (Finset.univ.filter (fun A : Fin (n + 1) × Fin 2 → Bool =>
      (A (0, 0), A (0, 1)) = c ∧ locValid ok top A = true)).card = W ok n top c := by
  classical
  induction n generalizing top c with
  | zero =>
    rw [card_firstRow_split]
    simp [rowAt, locValid, W]
  | succ n ih =>
    rw [card_firstRow_split, W_succ]
    simp_rw [rowAt_zero]
    calc
      _ = ∑ d : Row, ∑ B : Fin (n+1) × Fin 2 → Bool,
          if (B (0,0), B (0,1)) = d then
            if ok top c (some d) = true ∧ locValid ok (some c) B = true then 1 else 0
          else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro B _
        simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : ok top c (some d) = true
        · simp only [hd, true_and, ↓reduceIte]
          simpa only [← ite_and, ← Finset.card_filter] using ih (some c) d
        · simp [hd]

theorem card_topLeft (ok : Option Row → Row → Option Row → Bool) (n : ℕ) :
    (Finset.univ.filter (fun A : Fin (n + 1) × Fin 2 → Bool =>
      A (0, 0) = false ∧ locValid ok none A = true)).card
      = W ok n none (false, false) + W ok n none (false, true) := by
  classical
  rw [← card_firstRow ok n none (false,false), ← card_firstRow ok n none (false,true)]
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  cases h₀ : A (0,0) <;> cases h₁ : A (0,1) <;> simp [h₀, h₁]


theorem W_rec_of_base (ok : Option Row → Row → Option Row → Bool) (k c2 c1 c0 : ℕ)
    (h : ∀ p c, W ok (k + 4) p c =
      c2 * W ok (k + 2) p c + c1 * W ok (k + 1) p c + c0 * W ok k p c) :
    ∀ n p c, W ok (n + k + 4) p c =
      c2 * W ok (n + k + 2) p c + c1 * W ok (n + k + 1) p c + c0 * W ok (n + k) p c := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro p c
    simp only [Nat.succ_add]
    rw [W_succ, W_succ, W_succ, W_succ]
    simp_rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp

end HardinNx2

namespace OEIS297860
open HardinNx2

theorem W_base : ∀ p c, W ok234 4 p c =
    3 * W ok234 2 p c + 4 * W ok234 1 p c + 2 * W ok234 0 p c := by
  decide

theorem W_rec (n : ℕ) (p : Option Row) (c : Row) : W ok234 (n+4) p c =
    3 * W ok234 (n+2) p c + 4 * W ok234 (n+1) p c + 2 * W ok234 n p c :=
  W_rec_of_base ok234 0 3 4 2 W_base n p c

theorem rec_of_bridge (b : ℕ → ℕ)
    (hb : ∀ n, b (n+1) = W ok234 n none (false,false) + W ok234 n none (false,true)) :
    ∀ n : ℕ, 5 ≤ n → b n = 3*b (n-2) + 4*b (n-3) + 2*b (n-4) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m+5 := ⟨n-5, by omega⟩
  simp only [show m+5-2 = (m+2)+1 by omega,
    show m+5-3 = (m+1)+1 by omega, show m+5-4 = m+1 by omega]
  rw [show m+5 = (m+4)+1 by omega, hb, hb, hb, hb, W_rec, W_rec]
  ring

theorem init_of_bridge (b : ℕ → ℕ)
    (hb : ∀ n, b (n+1) = W ok234 n none (false,false) + W ok234 n none (false,true)) :
    b 1 = 0 ∧ b 2 = 1 ∧ b 3 = 2 ∧ b 4 = 5 := by
  have h1 := hb 0
  have h2 := hb 1
  have h3 := hb 2
  have h4 := hb 3
  norm_num [W, ok234, okOf, rsum] at h1 h2 h3 h4
  exact ⟨h1,h2,h3,h4⟩

theorem gf_of_rec (b : ℕ → ℕ) (h1 : b 1 = 0) (h2 : b 2 = 1) (h3 : b 3 = 2) (h4 : b 4 = 5)
    (hrec : ∀ n : ℕ, 5 ≤ n → b n = 3*b (n-2) + 4*b (n-3) + 2*b (n-4)) :
    (X : ℚ⟦X⟧)^2 * (1+2*X+2*X^2) * ((1+X)*(1-X-2*X^2-2*X^3))⁻¹ =
      PowerSeries.mk (fun n => if n=0 then (0 : ℚ) else (b n : ℚ)) := by
  let F : ℚ⟦X⟧ := PowerSeries.mk (fun n => if n=0 then (0 : ℚ) else (b n : ℚ))
  have hd : (1+X : ℚ⟦X⟧)*(1-X-2*X^2-2*X^3) = 1-3*X^2-4*X^3-2*X^4 := by ring
  rw [hd]
  symm
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2
  change F * (1-3*X^2-4*X^3-2*X^4) = X^2*(1+2*X+2*X^2)
  have he : F * (1-3*X^2-4*X^3-2*X^4) = F - 3*(F*X^2) - 4*(F*X^3) - 2*(F*X^4) := by ring
  have hn : (X : ℚ⟦X⟧)^2*(1+2*X+2*X^2) = X^2+2*X^3+2*X^4 := by ring
  rw [he, hn]
  ext n
  simp only [map_sub, map_add, coeff_ofNat_mul, coeff_mul_X_pow', coeff_X_pow,
    F, coeff_mk]
  by_cases h : n < 5
  · interval_cases n <;> norm_num [h1,h2,h3,h4]
  · have hr := hrec n (by omega)
    have hrq : (b n : ℚ) = 3*(b (n-2) : ℚ) + 4*(b (n-3) : ℚ) + 2*(b (n-4) : ℚ) := by
      exact_mod_cast hr
    simp only [show n ≠ 0 by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show n-2 ≠ 0 by omega, show n-3 ≠ 0 by omega,
      show n-4 ≠ 0 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, ↓reduceIte]
    linarith

end OEIS297860

-- Rule-bridge lemmas below are copied from the claude seat’s Bridge.lean.
namespace OEIS297860
open HardinNx2

/-- In an n × 2 array the column condition of `kingAdj` is automatic. -/
lemma kingAdj_iff {n : ℕ} (i i' : Fin n) (j j' : Fin 2) :
    kingAdj (i, j) (i', j') = true ↔
      (i, j) ≠ (i', j') ∧ (i : ℕ) ≤ i' + 1 ∧ (i' : ℕ) ≤ i + 1 := by
  unfold kingAdj
  rw [decide_eq_true_iff]
  have hj := j.isLt
  have hj' := j'.isLt
  constructor
  · rintro ⟨h1, h2, h3, -, -⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · show (j : ℕ) ≤ j' + 1
      omega
    · show (j' : ℕ) ≤ j + 1
      omega

lemma kingAdj_row_ne {n : ℕ} (i i' : Fin n) (j j' : Fin 2) (hne : (i : ℕ) ≠ i')
    (h1 : (i : ℕ) ≤ i' + 1) (h2 : (i' : ℕ) ≤ i + 1) : kingAdj (i, j) (i', j') = true := by
  rw [kingAdj_iff]
  refine ⟨?_, h1, h2⟩
  intro h
  exact hne (congrArg (fun p : Fin n × Fin 2 => (p.1 : ℕ)) h)

lemma kingAdj_far {n : ℕ} (i i' : Fin n) (j j' : Fin 2)
    (h : (i : ℕ) + 1 < i' ∨ (i' : ℕ) + 1 < i) : kingAdj (i, j) (i', j') = false := by
  rw [← Bool.not_eq_true, kingAdj_iff]
  rintro ⟨-, h1, h2⟩
  omega

/-- A sum over rows supported on the rows i-1, i, i+1 collapses to at most three terms. -/
lemma sum_three {n : ℕ} (i : Fin n) (t : Fin n → ℕ)
    (h : ∀ k : Fin n, (i : ℕ) + 1 < k ∨ (k : ℕ) + 1 < i → t k = 0) :
    ∑ k, t k = (if h : (i : ℕ) = 0 then 0 else t ⟨i - 1, by omega⟩) + t i
      + (if h : (i : ℕ) + 1 < n then t ⟨i + 1, h⟩ else 0) := by
  have e : ∀ k : Fin n, t k = (if (k : ℕ) + 1 = i then t k else 0) + (if k = i then t k else 0)
      + (if (k : ℕ) = i + 1 then t k else 0) := by
    intro k
    have hk : (k : ℕ) + 1 = i ∨ (k : ℕ) = i ∨ (k : ℕ) = i + 1 ∨
        ((i : ℕ) + 1 < k ∨ (k : ℕ) + 1 < i) := by omega
    rcases hk with h1 | h1 | h1 | h1
    · have h2 : k ≠ i := fun h => by subst h; omega
      have h3 : ¬ (k : ℕ) = i + 1 := by omega
      rw [if_pos h1, if_neg h2, if_neg h3]; simp
    · have h2 : k = i := Fin.ext h1
      have h3 : ¬ (k : ℕ) = i + 1 := by omega
      have h4 : ¬ (k : ℕ) + 1 = i := by omega
      rw [if_pos h2, if_neg h3, if_neg h4]; simp
    · have h2 : k ≠ i := fun h => by subst h; omega
      have h4 : ¬ (k : ℕ) + 1 = i := by omega
      rw [if_pos h1, if_neg h2, if_neg h4]; simp
    · rw [h k h1]; simp
  rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · by_cases h0 : (i : ℕ) = 0
      · rw [dif_pos h0]
        apply Finset.sum_eq_zero
        intro k _
        rw [if_neg (by omega)]
      · rw [dif_neg h0, Finset.sum_eq_single (⟨i - 1, by omega⟩ : Fin n)]
        · rw [if_pos (by show (i : ℕ) - 1 + 1 = i; omega)]
        · intro k _ hk
          rw [if_neg]
          intro hk'
          apply hk
          apply Fin.ext
          show (k : ℕ) = i - 1
          omega
        · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_ite_eq' Finset.univ i t, if_pos (Finset.mem_univ _)]
  · by_cases h0 : (i : ℕ) + 1 < n
    · rw [dif_pos h0, Finset.sum_eq_single (⟨i + 1, h0⟩ : Fin n)]
      · rw [if_pos rfl]
      · intro k _ hk
        rw [if_neg]
        intro hk'
        exact hk (Fin.ext hk')
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [dif_neg h0]
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg (by have := k.isLt; omega)]

/-- Same-row contribution: only the other cell of the row is a neighbor. -/
lemma row_self {n : ℕ} (A : Fin n × Fin 2 → Bool) (f : Bool → ℕ) (i : Fin n) : ∀ j : Fin 2,
    (if kingAdj (i, j) (i, 0) = true then f (A (i, 0)) else 0)
      + (if kingAdj (i, j) (i, 1) = true then f (A (i, 1)) else 0) = f (A (i, 1 - j)) := by
  have s0 : kingAdj (i, (0 : Fin 2)) (i, 0) = false := by simp [kingAdj]
  have s1 : kingAdj (i, (1 : Fin 2)) (i, 1) = false := by simp [kingAdj]
  have d01 : kingAdj (i, (0 : Fin 2)) (i, 1) = true := by simp [kingAdj]
  have d10 : kingAdj (i, (1 : Fin 2)) (i, 0) = true := by simp [kingAdj]
  rw [Fin.forall_fin_two]
  constructor
  · rw [s0, d01]; simp
  · rw [s1, d10]; simp

/-- generic in the weight f, so siblings counting unequal neighbors or 1-neighbors reuse it -/
theorem sum_kingAdj {n : ℕ} (A : Fin n × Fin 2 → Bool) (f : Bool → ℕ) (i : Fin n) (j : Fin 2) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin 2 => kingAdj (i, j) q = true), f (A q)
      = rsum f (if (i : ℕ) = 0 then none else rowAt A ((i : ℕ) - 1)) + f (A (i, 1 - j))
        + rsum f (rowAt A ((i : ℕ) + 1)) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [sum_three i]
  · congr 1
    · congr 1
      · by_cases h0 : (i : ℕ) = 0
        · rw [dif_pos h0, if_pos h0]; rfl
        · have hlt : (i : ℕ) - 1 < n := by omega
          rw [dif_neg h0, if_neg h0,
            kingAdj_row_ne i ⟨i - 1, hlt⟩ j 0 (by show (i : ℕ) ≠ i - 1; omega)
              (by show (i : ℕ) ≤ i - 1 + 1; omega) (by show (i : ℕ) - 1 ≤ i + 1; omega),
            kingAdj_row_ne i ⟨i - 1, hlt⟩ j 1 (by show (i : ℕ) ≠ i - 1; omega)
              (by show (i : ℕ) ≤ i - 1 + 1; omega) (by show (i : ℕ) - 1 ≤ i + 1; omega)]
          simp [rowAt, hlt, rsum]
      · exact row_self A f i j
    · by_cases h0 : (i : ℕ) + 1 < n
      · rw [dif_pos h0,
          kingAdj_row_ne i ⟨i + 1, h0⟩ j 0 (by show (i : ℕ) ≠ i + 1; omega)
            (by show (i : ℕ) ≤ i + 1 + 1; omega) (by show (i : ℕ) + 1 ≤ i + 1; omega),
          kingAdj_row_ne i ⟨i + 1, h0⟩ j 1 (by show (i : ℕ) ≠ i + 1; omega)
            (by show (i : ℕ) ≤ i + 1 + 1; omega) (by show (i : ℕ) + 1 ≤ i + 1; omega)]
        simp [rowAt, h0, rsum]
      · rw [dif_neg h0]
        simp [rowAt, h0, rsum]
  · intro k hk
    rw [kingAdj_far i k j 0 hk, kingAdj_far i k j 1 hk]
    simp

theorem sameNbrs_eq {n : ℕ} (A : Fin n × Fin 2 → Bool) (i : Fin n) (j : Fin 2) :
    sameNbrs A (i, j)
      = rsum (fun y => if y = A (i, j) then 1 else 0) (if (i : ℕ) = 0 then none else rowAt A ((i : ℕ) - 1))
        + (if A (i, 1 - j) = A (i, j) then 1 else 0)
        + rsum (fun y => if y = A (i, j) then 1 else 0) (rowAt A ((i : ℕ) + 1)) := by
  rw [← sum_kingAdj A (fun y => if y = A (i, j) then 1 else 0) i j]
  unfold sameNbrs
  rw [← Finset.filter_filter, Finset.card_filter]

/-- Row-local form of the cell rule at row i. -/
lemma ok234_row {n : ℕ} (A : Fin n × Fin 2 → Bool) (i : Fin n) :
    ok234 (if (i : ℕ) = 0 then none else rowAt A ((i : ℕ) - 1)) (A (i, 0), A (i, 1))
        (rowAt A ((i : ℕ) + 1)) = true ↔
      (sameNbrs A (i, 0) = 2 ∨ sameNbrs A (i, 0) = 3 ∨ sameNbrs A (i, 0) = 4) ∧
      (sameNbrs A (i, 1) = 2 ∨ sameNbrs A (i, 1) = 3 ∨ sameNbrs A (i, 1) = 4) := by
  rw [sameNbrs_eq, sameNbrs_eq]
  simp only [ok234, okOf, Bool.and_eq_true, decide_eq_true_iff]
  exact Iff.rfl

theorem valid_eq_locValid {n : ℕ} (A : Fin n × Fin 2 → Bool) : Valid A = locValid ok234 none A := by
  unfold Valid locValid
  rw [decide_eq_decide]
  constructor
  · intro h i
    exact (ok234_row A i).2 ⟨h (i, 0), h (i, 1)⟩
  · rintro h ⟨i, j⟩
    have := (ok234_row A i).1 (h i)
    revert j
    rw [Fin.forall_fin_two]
    exact this

theorem a_succ_filter (n : ℕ) : a (n + 1) = (Finset.univ.filter (fun A : Fin (n + 1) × Fin 2 → Bool =>
    A (0, 0) = false ∧ locValid ok234 none A = true)).card := by
  unfold a
  refine congrArg Finset.card (Finset.filter_congr fun A _ => ?_)
  rw [valid_eq_locValid]
  constructor
  · rintro ⟨h, v⟩
    exact ⟨h (Nat.succ_pos n), v⟩
  · rintro ⟨h, v⟩
    exact ⟨fun _ => h, v⟩

end OEIS297860

namespace OEIS297860
open HardinNx2

theorem full_of_bridge (b : ℕ → ℕ)
    (hb : ∀ n, b (n+1) = W ok234 n none (false,false) + W ok234 n none (false,true)) :
    (∀ n : ℕ, 5 ≤ n → b n = 3 * b (n - 2) + 4 * b (n - 3) + 2 * b (n - 4)) ∧
    ((X : ℚ⟦X⟧) ^ 2 * (1 + 2 * X + 2 * X ^ 2) * ((1 + X) * (1 - X - 2 * X ^ 2 - 2 * X ^ 3))⁻¹ =
      PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (b n : ℚ))) := by
  have hr := rec_of_bridge b hb
  obtain ⟨h1,h2,h3,h4⟩ := init_of_bridge b hb
  exact ⟨hr, gf_of_rec b h1 h2 h3 h4 hr⟩

theorem full_result :
    (∀ n : ℕ, 5 ≤ n → a n = 3 * a (n - 2) + 4 * a (n - 3) + 2 * a (n - 4)) ∧
    ((X : ℚ⟦X⟧) ^ 2 * (1 + 2 * X + 2 * X ^ 2) * ((1 + X) * (1 - X - 2 * X ^ 2 - 2 * X ^ 3))⁻¹ =
      PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))) := by
  apply full_of_bridge a
  intro n
  rw [a_succ_filter, card_topLeft]

end OEIS297860
