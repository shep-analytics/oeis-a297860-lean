import Mathlib

/-! OEIS A297860: Hardin's empirical recurrence and the empirical generating function.
This is the Claude formalization, chosen as the primary file; a second formalization by Codex
is in `alternatives/codex/`. The definitions in the `OEIS297860` namespace are verbatim from
`Statement.lean`, and `full_result` is the theorem `main` of `Statement.lean`.
The `HardinNx2` namespace is a reusable row-state counting framework for n X 2 arrays, generic
in the local rule; it is a routine transfer-matrix argument, not new mathematics. -/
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

namespace OEIS297860   -- verbatim from /storage/math/oeis-a297860/Statement.lean
def kingAdj {n : ℕ} (p q : Fin n × Fin 2) : Bool :=
  decide (p ≠ q ∧ (p.1 : ℕ) ≤ q.1 + 1 ∧ (q.1 : ℕ) ≤ p.1 + 1 ∧ (p.2 : ℕ) ≤ q.2 + 1 ∧ (q.2 : ℕ) ≤ p.2 + 1)
def sameNbrs {n : ℕ} (A : Fin n × Fin 2 → Bool) (p : Fin n × Fin 2) : ℕ :=
  (Finset.univ.filter (fun q => kingAdj p q = true ∧ A q = A p)).card
def Valid {n : ℕ} (A : Fin n × Fin 2 → Bool) : Bool :=
  decide (∀ p, sameNbrs A p = 2 ∨ sameNbrs A p = 3 ∨ sameNbrs A p = 4)
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin n × Fin 2 → Bool =>
    (∀ h : 0 < n, A (⟨0, h⟩, 0) = false) ∧ Valid A = true)).card
end OEIS297860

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

/-! ## P3: the finite part (statewise recurrence for W) -/
namespace HardinNx2

/-- One transfer step, as a linear functional of the depth-n table. -/
def step (ok : Option Row → Row → Option Row → Bool) (p : Option Row) (c : Row)
    (F : Option Row → Row → ℕ) : ℕ :=
  (if ok p c (some (false, false)) then F (some c) (false, false) else 0) +
  (if ok p c (some (false, true)) then F (some c) (false, true) else 0) +
  (if ok p c (some (true, false)) then F (some c) (true, false) else 0) +
  (if ok p c (some (true, true)) then F (some c) (true, true) else 0)

lemma W_step (ok : Option Row → Row → Option Row → Bool) (n : ℕ) (p : Option Row) (c : Row) :
    W ok (n + 1) p c = step ok p c (W ok n) := rfl

lemma step_lin (ok : Option Row → Row → Option Row → Bool) (p : Option Row) (c : Row)
    (c2 c1 c0 : ℕ) (F2 F1 F0 : Option Row → Row → ℕ) :
    step ok p c (fun q d => c2 * F2 q d + c1 * F1 q d + c0 * F0 q d)
      = c2 * step ok p c F2 + c1 * step ok p c F1 + c0 * step ok p c F0 := by
  unfold step
  split_ifs <;> ring

/-- Generic: a statewise linear relation between depths k+4, k+2, k+1, k propagates to all
deeper levels. -/
theorem W_rec_of_base (ok : Option Row → Row → Option Row → Bool) (c2 c1 c0 : ℕ)
    (h : ∀ p c, W ok 4 p c = c2 * W ok 2 p c + c1 * W ok 1 p c + c0 * W ok 0 p c) :
    ∀ n p c, W ok (n + 4) p c = c2 * W ok (n + 2) p c + c1 * W ok (n + 1) p c + c0 * W ok n p c := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    intro p c
    have e : W ok (n + 4) = fun q d => c2 * W ok (n + 2) q d + c1 * W ok (n + 1) q d + c0 * W ok n q d := by
      funext q d; exact ih q d
    show W ok ((n + 4) + 1) p c = c2 * W ok ((n + 2) + 1) p c + c1 * W ok ((n + 1) + 1) p c
      + c0 * W ok (n + 1) p c
    rw [W_step ok (n + 4), W_step ok (n + 2), W_step ok (n + 1), W_step ok n, e, step_lin]

theorem W_base : ∀ p c, W ok234 4 p c = 3 * W ok234 2 p c + 4 * W ok234 1 p c + 2 * W ok234 0 p c := by
  decide +kernel

theorem W_rec : ∀ n p c, W ok234 (n + 4) p c
    = 3 * W ok234 (n + 2) p c + 4 * W ok234 (n + 1) p c + 2 * W ok234 n p c :=
  W_rec_of_base ok234 3 4 2 W_base

end HardinNx2

namespace OEIS297860
open HardinNx2

theorem rec_of_bridge (b : ℕ → ℕ)
    (hb : ∀ n, b (n + 1) = W ok234 n none (false, false) + W ok234 n none (false, true)) :
    ∀ m : ℕ, b (m + 5) = 3 * b (m + 3) + 4 * b (m + 2) + 2 * b (m + 1) := by
  intro m
  rw [hb (m + 4), hb (m + 2), hb (m + 1), hb m, W_rec, W_rec]
  ring

theorem gf_of_rec (b : ℕ → ℕ) (h1 : b 1 = 0) (h2 : b 2 = 1) (h3 : b 3 = 2) (h4 : b 4 = 5)
    (hrec : ∀ m : ℕ, b (m + 5) = 3 * b (m + 3) + 4 * b (m + 2) + 2 * b (m + 1)) :
    (X : ℚ⟦X⟧) ^ 2 * (1 + 2 * X + 2 * X ^ 2) * ((1 + X) * (1 - X - 2 * X ^ 2 - 2 * X ^ 3))⁻¹ =
      PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (b n : ℚ)) := by
  have hc : constantCoeff ((1 + X) * (1 - X - 2 * X ^ 2 - 2 * X ^ 3) : ℚ⟦X⟧) ≠ 0 := by
    simp
  symm
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hc]
  have c3 : (C (3 : ℚ) : ℚ⟦X⟧) = 3 := map_ofNat _ 3
  have c4 : (C (4 : ℚ) : ℚ⟦X⟧) = 4 := map_ofNat _ 4
  have c2 : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat _ 2
  set F : ℚ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (b n : ℚ)) with hF
  have e1 : F * ((1 + X) * (1 - X - 2 * X ^ 2 - 2 * X ^ 3))
      = F - C (3 : ℚ) * (F * X ^ 2) - C (4 : ℚ) * (F * X ^ 3) - C (2 : ℚ) * (F * X ^ 4) := by
    rw [c3, c4, c2]; ring
  have e2 : (X : ℚ⟦X⟧) ^ 2 * (1 + 2 * X + 2 * X ^ 2)
      = X ^ 2 + C (2 : ℚ) * X ^ 3 + C (2 : ℚ) * X ^ 4 := by
    rw [c2]; ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, hF, coeff_mk]
  match n with
  | 0 => simp
  | 1 => simp [h1]
  | 2 => simp [h1, h2]
  | 3 => simp [h1, h2, h3]
  | 4 => simp [h1, h2, h3, h4]; norm_num
  | m + 5 =>
    have hr : (b (m + 5) : ℚ) = 3 * b (m + 3) + 4 * b (m + 2) + 2 * b (m + 1) := by
      exact_mod_cast hrec m
    have s2 : m + 5 - 2 = m + 3 := by omega
    have s3 : m + 5 - 3 = m + 2 := by omega
    have s4 : m + 5 - 4 = m + 1 := by omega
    rw [s2, s3, s4, hr]
    simp
    ring

theorem full_of_bridge (b : ℕ → ℕ)
    (hb : ∀ n, b (n + 1) = W ok234 n none (false, false) + W ok234 n none (false, true)) :
    (∀ n : ℕ, 5 ≤ n → b n = 3 * b (n - 2) + 4 * b (n - 3) + 2 * b (n - 4)) ∧
    ((X : ℚ⟦X⟧) ^ 2 * (1 + 2 * X + 2 * X ^ 2) * ((1 + X) * (1 - X - 2 * X ^ 2 - 2 * X ^ 3))⁻¹ =
      PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (b n : ℚ))) := by
  have hrec := rec_of_bridge b hb
  refine ⟨?_, gf_of_rec b ?_ ?_ ?_ ?_ hrec⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have s2 : m + 5 - 2 = m + 3 := by omega
    have s3 : m + 5 - 3 = m + 2 := by omega
    have s4 : m + 5 - 4 = m + 1 := by omega
    rw [s2, s3, s4]
    exact hrec m
  · rw [hb 0]; decide +kernel
  · rw [hb 1]; decide +kernel
  · rw [hb 2]; decide +kernel
  · rw [hb 3]; decide +kernel

end OEIS297860

/-! ## P2: row counting (split off the top row) -/
namespace HardinNx2

theorem W_succ (ok : Option Row → Row → Option Row → Bool) (n : ℕ) (p : Option Row) (c : Row) :
    W ok (n + 1) p c = ∑ d : Row, if ok p c (some d) = true then W ok n (some c) d else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, W]
  ring

def tail {n : ℕ} (A : Fin (n + 1) × Fin 2 → Bool) : Fin n × Fin 2 → Bool :=
  fun q => A (q.1.succ, q.2)

def cons {n : ℕ} (c : Row) (B : Fin n × Fin 2 → Bool) : Fin (n + 1) × Fin 2 → Bool :=
  fun q => Fin.cases (if q.2 = 0 then c.1 else c.2) (fun i => B (i, q.2)) q.1

lemma tail_cons {n : ℕ} (c : Row) (B : Fin n × Fin 2 → Bool) : tail (cons c B) = B := rfl

lemma cons_row0 {n : ℕ} (c : Row) (B : Fin n × Fin 2 → Bool) :
    (cons c B (0, 0), cons c B (0, 1)) = c := by
  simp [cons]

lemma cons_tail {n : ℕ} (A : Fin (n + 1) × Fin 2 → Bool) :
    cons (A (0, 0), A (0, 1)) (tail A) = A := by
  funext ⟨i, j⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · revert j
    rw [Fin.forall_fin_two]
    constructor <;> simp [cons]
  · rfl

lemma rowAt_zero {n : ℕ} (A : Fin (n + 1) × Fin 2 → Bool) :
    rowAt A 0 = some (A (0, 0), A (0, 1)) := by
  simp [rowAt]

lemma rowAt_tail {n : ℕ} (A : Fin (n + 1) × Fin 2 → Bool) (i : ℕ) :
    rowAt A (i + 1) = rowAt (tail A) i := by
  by_cases h : i < n
  · simp [rowAt, h, tail, Fin.succ]
  · simp [rowAt, h]

lemma locValid_tail {n : ℕ} (ok : Option Row → Row → Option Row → Bool)
    (top : Option Row) (A : Fin (n + 1) × Fin 2 → Bool) :
    locValid ok top A = true ↔
      ok top (A (0, 0), A (0, 1)) (rowAt (tail A) 0) = true ∧
      locValid ok (some (A (0, 0), A (0, 1))) (tail A) = true := by
  unfold locValid
  rw [decide_eq_true_iff, decide_eq_true_iff, Fin.forall_fin_succ]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · have e : rowAt A (((0 : Fin (n + 1)) : ℕ) + 1) = rowAt (tail A) 0 := rowAt_tail A 0
    rw [e]
    rfl
  · have e1 : rowAt A ((i.succ : ℕ) + 1) = rowAt (tail A) ((i : ℕ) + 1) := rowAt_tail A _
    have e2 : (if (i.succ : ℕ) = 0 then top else rowAt A ((i.succ : ℕ) - 1))
        = (if (i : ℕ) = 0 then some (A (0, 0), A (0, 1)) else rowAt (tail A) ((i : ℕ) - 1)) := by
      have hs : ¬ ((i.succ : ℕ) = 0) := by simp
      rw [if_neg hs]
      show rowAt A (i : ℕ) = _
      by_cases h0 : (i : ℕ) = 0
      · rw [if_pos h0, h0, rowAt_zero]
      · rw [if_neg h0]
        have : (i : ℕ) = ((i : ℕ) - 1) + 1 := by omega
        rw [this, rowAt_tail]
        simp
    rw [e1, e2]
    rfl

lemma card_split (ok : Option Row → Row → Option Row → Bool) (n : ℕ) (top : Option Row) (c : Row) :
    (Finset.univ.filter (fun A : Fin (n + 1) × Fin 2 → Bool =>
      (A (0, 0), A (0, 1)) = c ∧ locValid ok top A = true)).card =
    (Finset.univ.filter (fun B : Fin n × Fin 2 → Bool =>
      ok top c (rowAt B 0) = true ∧ locValid ok (some c) B = true)).card := by
  apply Finset.card_nbij' (i := tail) (j := cons c)
  · intro A hA
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hA ⊢
    obtain ⟨h1, h2⟩ := hA
    rw [locValid_tail, h1] at h2
    exact h2
  · intro B hB
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB ⊢
    refine ⟨cons_row0 c B, ?_⟩
    rw [locValid_tail, cons_row0, tail_cons]
    exact hB
  · intro A hA
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hA
    rw [← hA.1]
    exact cons_tail A
  · intro B _
    exact tail_cons c B

lemma card_fiber (ok : Option Row → Row → Option Row → Bool) (n : ℕ) (top : Option Row) (c : Row) :
    (Finset.univ.filter (fun B : Fin (n + 1) × Fin 2 → Bool =>
      ok top c (rowAt B 0) = true ∧ locValid ok (some c) B = true)).card =
    ∑ d : Row, if ok top c (some d) = true then
      (Finset.univ.filter (fun B : Fin (n + 1) × Fin 2 → Bool =>
        (B (0, 0), B (0, 1)) = d ∧ locValid ok (some c) B = true)).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun B : Fin (n + 1) × Fin 2 → Bool => (B (0, 0), B (0, 1)))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.filter_filter]
  by_cases h : ok top c (some d) = true
  · rw [if_pos h]
    congr 1
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAt_zero]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩
      exact ⟨⟨by rw [h3]; exact h, h2⟩, h3⟩
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro B - ⟨⟨h1, _⟩, h3⟩
    rw [rowAt_zero, h3] at h1
    exact h h1

theorem card_firstRow (ok : Option Row → Row → Option Row → Bool) :
    ∀ (n : ℕ) (top : Option Row) (c : Row),
    (Finset.univ.filter (fun A : Fin (n + 1) × Fin 2 → Bool =>
      (A (0, 0), A (0, 1)) = c ∧ locValid ok top A = true)).card = W ok n top c := by
  intro n
  induction n with
  | zero =>
    intro top c
    rw [card_split]
    have hr : ∀ B : Fin 0 × Fin 2 → Bool, rowAt B 0 = none := fun B => by simp [rowAt]
    have hl : ∀ B : Fin 0 × Fin 2 → Bool, locValid ok (some c) B = true := fun B => by
      simp [locValid]
    simp only [hr, hl, and_true]
    by_cases h : ok top c none = true
    · simp [W, h]
    · simp [W, h]
  | succ n ih =>
    intro top c
    rw [card_split, card_fiber, W_succ]
    simp only [ih]

theorem card_topLeft (ok : Option Row → Row → Option Row → Bool) (n : ℕ) :
    (Finset.univ.filter (fun A : Fin (n + 1) × Fin 2 → Bool =>
      A (0, 0) = false ∧ locValid ok none A = true)).card
      = W ok n none (false, false) + W ok n none (false, true) := by
  rw [← card_firstRow, ← card_firstRow, ← Finset.card_union_of_disjoint]
  · congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Prod.mk.injEq]
    cases h : A (0, 1) <;> simp
  · rw [Finset.disjoint_filter]
    rintro A - ⟨h1, _⟩ ⟨h2, _⟩
    rw [h1] at h2
    exact absurd h2 (by decide)

end HardinNx2

namespace OEIS297860
open HardinNx2

theorem full_result :
    (∀ n : ℕ, 5 ≤ n → a n = 3 * a (n - 2) + 4 * a (n - 3) + 2 * a (n - 4)) ∧
    ((X : ℚ⟦X⟧) ^ 2 * (1 + 2 * X + 2 * X ^ 2) * ((1 + X) * (1 - X - 2 * X ^ 2 - 2 * X ^ 3))⁻¹ =
      PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))) :=
  full_of_bridge a (fun n => by rw [a_succ_filter, card_topLeft])

end OEIS297860

#print axioms OEIS297860.full_result
