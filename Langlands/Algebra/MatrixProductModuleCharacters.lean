import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Pi

/-! # Character comparison for modules of a product of split matrix algebras -/

noncomputable section

open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Algebra

variable {k J I : Type*} [Field k]
  [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

local notation "R" => (J → Matrix I I k)

private def blockUnit (j : J) (a b : I) : R := Pi.single j (Matrix.single a b 1)

omit [Fintype J] in
private theorem blockUnit_mul_same (j : J) (a b c : I) :
    (blockUnit j a b : R) * blockUnit j b c = blockUnit j a c := by
  funext l
  by_cases h : j = l
  · subst l
    simp [blockUnit, Matrix.single_mul_single_same]
  · simp [blockUnit, Pi.single_eq_of_ne (Ne.symm h)]

omit [Fintype J] in
private theorem blockUnit_mul_row_ne (j : J) (a b c d : I) (h : b ≠ c) :
    (blockUnit j a b : R) * blockUnit j c d = 0 := by
  funext l
  by_cases hl : j = l
  · subst l
    simp [blockUnit, Matrix.single_mul_single_of_ne _ _ _ _ h]
  · simp [blockUnit, Pi.single_eq_of_ne (Ne.symm hl)]

omit [Fintype J] in
private theorem blockUnit_mul_index_ne (j j' : J) (a b c d : I) (h : j ≠ j') :
    (blockUnit j a b : R) * blockUnit j' c d = 0 := by
  funext l
  by_cases hl : j = l
  · subst l
    simp [blockUnit, Pi.single_eq_of_ne h]
  · simp [blockUnit, Pi.single_eq_of_ne (Ne.symm hl)]

private theorem sum_blockUnit_diag : (∑ j : J, ∑ i : I, blockUnit j i i : R) = 1 := by
  funext j
  simp only [Finset.sum_apply, Pi.one_apply]
  rw [Finset.sum_eq_single j]
  · simp only [blockUnit, Pi.single_eq_same]
    exact Matrix.sum_single_one
  · intro l _ hl
    simp [blockUnit, Pi.single_eq_of_ne (Ne.symm hl)]
  · simp

omit [Fintype J] in
private theorem blockUnit_row_mul (j : J) (a b : I) (g : R) :
    blockUnit j a b * g = ∑ c : I, g j b c • blockUnit j a c := by
  funext l
  simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, blockUnit]
  by_cases h : j = l
  · subst l
    simp only [Pi.single_eq_same]
    ext i d
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hi : i = a
    · subst i
      rw [Matrix.single_mul_apply_same, one_mul, Finset.sum_eq_single d]
      · simp
      · intro c _ hc
        simp [Matrix.single, hc]
      · simp
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]
      symm
      apply Finset.sum_eq_zero
      intro c _
      simp [Matrix.single, Ne.symm hi]
  · simp [Pi.single_eq_of_ne (Ne.symm h)]

variable (i₀ : I) (ρ : (J → Matrix I I k) →ₐ[k] Module.End k V)

/-- Multiplicity space cut out by one diagonal matrix unit in the factor `j`. -/
abbrev matrixProductMultiplicitySpace (j : J) := LinearMap.range (ρ (blockUnit j i₀ i₀))

private def coordinates : V →ₗ[k] (∀ j : J, I → matrixProductMultiplicitySpace i₀ ρ j) :=
  LinearMap.pi fun j => LinearMap.pi fun i => (ρ (blockUnit j i₀ i)).codRestrict _ (fun x =>
    ⟨ρ (blockUnit j i₀ i) x, by rw [← Module.End.mul_apply, ← map_mul, blockUnit_mul_same]⟩)

omit [Fintype J] in
@[simp] private theorem coordinate_val (x : V) (j : J) (i : I) :
    (coordinates i₀ ρ x j i).val = ρ (blockUnit j i₀ i) x := rfl

omit [Fintype J] in
private theorem corner_fixed (j : J) (x : matrixProductMultiplicitySpace i₀ ρ j) : ρ (blockUnit j i₀ i₀) x.val = x.val := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy, ← Module.End.mul_apply, ← map_mul, blockUnit_mul_same]

/-- Reconstruction of a matrix-algebra module from its matrix-unit coordinates. -/
def matrixProductCoordinateEquiv : V ≃ₗ[k] (∀ j : J, I → matrixProductMultiplicitySpace i₀ ρ j) := by
  let assemble (z : ∀ j : J, I → matrixProductMultiplicitySpace i₀ ρ j) : V :=
    ∑ j : J, ∑ i : I, ρ (blockUnit j i i₀) (z j i).val
  refine LinearEquiv.ofLinearMap (f := coordinates i₀ ρ) (g := (show (∀ j : J, I → matrixProductMultiplicitySpace i₀ ρ j) →ₗ[k] V from
    { toFun := assemble
      map_add' := fun x y => by simp [assemble, Finset.sum_add_distrib]
      map_smul' := fun a x => by simp [assemble, Finset.smul_sum] })) ?_ ?_
  · apply LinearMap.ext
    intro x
    change coordinates i₀ ρ (assemble x) = x
    funext j i
    apply Subtype.ext
    change ρ (blockUnit j i₀ i) (assemble x) = (x j i).val
    simp only [assemble, map_sum, ← Module.End.mul_apply, ← _root_.map_mul]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · rw [blockUnit_mul_same, corner_fixed]
      · intro b _ hb
        rw [blockUnit_mul_row_ne _ _ _ _ _ (Ne.symm hb), map_zero, LinearMap.zero_apply]
      · simp
    · intro l _ hl
      simp only [blockUnit_mul_index_ne _ _ _ _ _ _ (Ne.symm hl), map_zero, LinearMap.zero_apply,
        Finset.sum_const_zero]
    · simp
  · ext x : 1
    change assemble (coordinates i₀ ρ x) = x
    simp only [assemble, coordinate_val, ← Module.End.mul_apply, ← _root_.map_mul, blockUnit_mul_same]
    calc
      _ = ρ (∑ j : J, ∑ i : I, blockUnit j i i) x := by simp only [map_sum, LinearMap.sum_apply]
      _ = _ := by rw [sum_blockUnit_diag, map_one, Module.End.one_apply]

private theorem coordinateEquiv_action (a : R) (x : V) (j : J) (i : I) :
    matrixProductCoordinateEquiv i₀ ρ (ρ a x) j i = ∑ b : I, a j i b • matrixProductCoordinateEquiv i₀ ρ x j b := by
  apply Subtype.ext
  change ρ (blockUnit j i₀ i) (ρ a x) = _
  rw [← Module.End.mul_apply, ← _root_.map_mul, blockUnit_row_mul]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul]
  rfl

/-- Over a product of split matrix algebras, the character determines the
entire finite module. -/
theorem exists_matrixProductEquiv_of_trace_eq [CharZero k] [Module.Finite k V] [Module.Finite k W]
    (i₀ : I) (τ : R →ₐ[k] Module.End k W)
    (h : ∀ a : R, LinearMap.trace k V (ρ a) = LinearMap.trace k W (τ a)) :
    ∃ e : V ≃ₗ[k] W, ∀ (a : R) x, e (ρ a x) = τ a (e x) := by
  let f (j : J) : matrixProductMultiplicitySpace i₀ ρ j ≃ₗ[k] matrixProductMultiplicitySpace i₀ τ j := LinearEquiv.ofFinrankEq _ _ (by
    have hρ : IsIdempotentElem (ρ (blockUnit j i₀ i₀)) := by
      rw [IsIdempotentElem, ← map_mul, blockUnit_mul_same]
    have hτ : IsIdempotentElem (τ (blockUnit j i₀ i₀)) := by
      rw [IsIdempotentElem, ← map_mul, blockUnit_mul_same]
    have hj := h (blockUnit j i₀ i₀)
    have hr := (LinearMap.isProj_range_iff_isIdempotentElem _).mpr hρ
    have ht := (LinearMap.isProj_range_iff_isIdempotentElem _).mpr hτ
    rw [hr.trace, ht.trace] at hj
    exact_mod_cast hj)
  let t := LinearEquiv.piCongrRight fun j => LinearEquiv.piCongrRight fun _ : I => f j
  let e := (matrixProductCoordinateEquiv i₀ ρ).trans (t.trans (matrixProductCoordinateEquiv i₀ τ).symm)
  refine ⟨e, fun a x => (matrixProductCoordinateEquiv i₀ τ).injective ?_⟩
  have he (y : V) (j : J) (i : I) :
      matrixProductCoordinateEquiv i₀ τ (e y) j i = f j (matrixProductCoordinateEquiv i₀ ρ y j i) := by
    simp [e, t]
  funext j i
  rw [he, coordinateEquiv_action, coordinateEquiv_action, map_sum]
  simp only [map_smul, he]

end Langlands.Algebra
