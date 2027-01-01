import Langlands.Group.GL.Transvection
import Langlands.Group.GL.UpperBruhatCells
import Langlands.GroupScheme.Rational.GeneralLinearCharacterMatrices

/-! # Scalar representatives modulo involutions in the general linear group -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ScalarPower
open GeneralLinear GeneralLinear.Iwasawa Matrix.GeneralLinearGroup

variable {K : Type*} [Field K] {n : ℕ} {B : Type*} [Group B]
    (φ : GeneralLinear n K →* B) (hk : ∀ g, g * g = 1 → φ g = 1)

/-- The diagonal embedding of one entry. -/
def entry (i : Fin n) : Kˣ →* GeneralLinear n K :=
  GroupScheme.GeneralLinear.coordinateDiagonalUnits K i

include hk in
private theorem same_entry (i j : Fin n) (t : Kˣ) : φ (entry i t) = φ (entry j t) := by
  let w := Equiv.swap i j
  have hw : φ (permutation n K w) = 1 := hk _ (by
    rw [← map_mul, show w * w = 1 by simp [w], map_one])
  have hd : (fun l => (Pi.mulSingle i t : Fin n → Kˣ) (w⁻¹ l)) = Pi.mulSingle j t := by
    funext l
    have he : w⁻¹ l = i ↔ l = j := by change w.symm l = i ↔ _; rw [Equiv.symm_apply_eq]; simp [w]
    by_cases h : l = j
    · rw [he.mpr h, h, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne (mt he.mp h), Pi.mulSingle_eq_of_ne h]
  have e := permutation_mul_diagonalUnits n w (Pi.mulSingle i t)
  rw [hd] at e
  have he := congrArg φ e
  rw [map_mul, map_mul, hw, one_mul, mul_one] at he
  exact he

include hk in
private theorem diagonal (i : Fin n) (d : Fin n → Kˣ) :
    φ (diagonalUnits d) = φ (entry i (∏ j, d j)) := by
  let a (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then d j else (1 : Kˣ)
  suffices ∀ s, φ (diagonalUnits (a s)) = φ (entry i (∏ j ∈ s, d j)) by
    simpa [a] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [show a ∅ = 1 by ext; simp [a], map_one, map_one, Finset.prod_empty, map_one, map_one]
  | @insert j s hj ih =>
    have ha : a (insert j s) = Pi.mulSingle j (d j) * a s := by
      funext l
      by_cases he : l = j
      · subst l; simp [a, hj]
      · simp [a, he]
    rw [ha, map_mul, map_mul, ih, Finset.prod_insert hj, map_mul, map_mul]
    exact congrArg (· * _) (same_entry φ hk j i (d j))

include hk in
private theorem elementary (i j : Fin n) (hij : i ≠ j) (c : K) :
    φ (transvectionUnit i j hij c) = 1 := by
  let d : Fin n → Kˣ := fun l => if l = i then -1 else 1
  let D := diagonalUnits d
  let g := transvectionUnit i j hij c
  have hd : D * D = 1 := by
    have he : d * d = 1 := by ext l; by_cases hl : l = i <;> simp [hl, d]
    rw [show D * D = diagonalUnits (d * d) from (map_mul _ _ _).symm, he, map_one]
  have he : D * g = g⁻¹ * D := by
    apply Units.ext
    ext l m
    change (Matrix.diagonal (fun l => (d l : K)) * Matrix.transvection i j c) l m =
      (Matrix.transvection i j (-c) * Matrix.diagonal (fun l => (d l : K))) l m
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hl : l = m
    · subst m
      have hn : ¬ (i = l ∧ j = l) := fun h => hij (h.1.trans h.2.symm)
      simp [Matrix.transvection, hn, mul_comm]
    by_cases h : i = l ∧ j = m
    · obtain ⟨rfl, rfl⟩ := h
      simp [Matrix.transvection, d, Ne.symm hij, hij]
    · simp [Matrix.transvection, h, hl]
  have h₀ : (g * D) * (g * D) = 1 := by
    rw [mul_assoc, ← mul_assoc D, he, mul_assoc g⁻¹, hd, mul_one, mul_inv_cancel]
  have hf := hk _ h₀
  rwa [map_mul, hk _ hd, mul_one] at hf

include hk in
theorem factors (i : Fin n) (g : GeneralLinear n K) : φ g = φ (entry i (det g)) := by
  let P : Matrix (Fin n) (Fin n) K → Prop :=
    fun A => ∀ u : GeneralLinear n K, u.val = A → φ u = φ (entry i (det u))
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero P g.val g.det_ne_zero
    (hdiag := ?_) (htransvec := ?_) (hmul := ?_) g rfl
  · intro d hd u hu
    have hn : ∀ j, d j ≠ 0 := by
      simpa only [Matrix.det_diagonal, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] using hd
    let v (j : Fin n) := Units.mk0 (d j) (hn j)
    have he : u = diagonalUnits v := Units.ext hu
    rw [he, det_diagonalUnits, diagonal φ hk i]
  · intro t u hu
    have he : u = transvectionUnit t.i t.j t.hij t.c := Units.ext hu
    have hd : det u = 1 := Units.ext (by
      change u.val.det = 1
      rw [hu]; exact Matrix.det_transvection_of_ne _ _ t.hij _)
    rw [hd, map_one, map_one, he, elementary φ hk]
  · intro A B hA hB ha hb u hu
    let a := mkOfDetNeZero A hA
    let b := mkOfDetNeZero B hB
    rw [show u = a * b from Units.ext hu, map_mul, ha a rfl, hb b rfl, map_mul, map_mul, map_mul]

include hk in
theorem scalar_power (g : GeneralLinear n K) : φ g ^ n = φ (scalar (Fin n) (det g)) := by
  by_cases hn : n = 0
  · subst n
    rw [pow_zero, show scalar (Fin 0) (det g) = 1 by exact Subsingleton.elim _ _, map_one]
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  rw [factors φ hk i g, factors φ hk i (scalar _ _), det_scalar, Fintype.card_fin, map_pow, map_pow]

/-- No normality of the test subgroup is required. -/
theorem pow_mem (H : Subgroup (GeneralLinear n K)) (h : ∀ g, g * g = 1 → g ∈ H)
    (g : GeneralLinear n K) (t : ℕ) (ht : scalar (Fin n) (det g) ^ t ∈ H) :
    g ^ (n * t) ∈ H := by
  let N := Subgroup.closure {x : GeneralLinear n K | x * x = 1}
  have hn : N ≤ H := by
    unfold N
    rw [Subgroup.closure_le]
    exact fun x hx => h x hx
  have : N.Normal := by
    constructor
    intro x hx y
    have he : N ≤ N.comap (MulAut.conj y).toMonoidHom := by
      unfold N
      rw [Subgroup.closure_le]
      intro z hz
      apply Subgroup.subset_closure
      change MulAut.conj y z * MulAut.conj y z = 1
      rw [← map_mul, show z * z = 1 from hz, map_one]
    exact he hx
  let q := QuotientGroup.mk' N
  have hq : ∀ x, x * x = 1 → q x = 1 :=
    fun x hx => (QuotientGroup.eq_one_iff x).mpr (Subgroup.subset_closure hx)
  have he : q (g ^ (n * t)) = q (scalar (Fin n) (det g) ^ t) := by
    rw [map_pow, pow_mul, scalar_power q hq, map_pow]
  have hd : g ^ (n * t) / scalar (Fin n) (det g) ^ t ∈ N := QuotientGroup.eq_iff_div_mem.mp he
  simpa only [div_mul_cancel] using H.mul_mem (hn hd) ht

end Langlands.Endoscopy.GenericIntertwining.ScalarPower
