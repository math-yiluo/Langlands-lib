import Langlands.Algebra.ReductiveCenterProjection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-!
# A nondegenerate form on a real Lie algebra with central radical
-/

namespace Langlands.Algebra

open LieAlgebra Module

noncomputable section

variable {L κ : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [HasCentralRadical ℝ L] [Fintype κ]

local notation "Z" => (center ℝ L : Submodule ℝ L)
local notation "P" => centerDerivedProjection (k := ℝ) (L := L)
local notation "K" => killingForm ℝ L

/-- The Killing form plus the coordinate pairing on the projection to the center. -/
def reductiveInvariantForm (c : Basis κ ℝ Z) : LinearMap.BilinForm ℝ L :=
  K + ∑ j : κ, (LinearMap.mul ℝ ℝ).compl₁₂ ((c.coord j).comp P) ((c.coord j).comp P)

theorem reductiveInvariantForm_apply (c : Basis κ ℝ Z) (x y : L) :
    reductiveInvariantForm c x y =
      K x y + ∑ j, c.repr (P x) j * c.repr (P y) j := by
  simp [reductiveInvariantForm, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

theorem reductiveInvariantForm_isSymm (c : Basis κ ℝ Z) :
    (reductiveInvariantForm c).IsSymm := by
  constructor
  intro x y
  simp only [reductiveInvariantForm_apply]
  congr 1
  · exact LieModule.traceForm_comm ℝ L L x y
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem reductiveInvariantForm_nondegenerate (c : Basis κ ℝ Z) :
    (reductiveInvariantForm c).Nondegenerate := by
  have hleft : ∀ x : L, (∀ y : L, reductiveInvariantForm c x y = 0) → x = 0 := by
    intro x hx
    have hPorth : (P x : L) ∈ (K).orthogonal ⊤ := by
      rw [killingOrthogonal_top_eq_center]
      exact (P x).property
    have hK : K x (P x) = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp hPorth x Submodule.mem_top
    have hsum : ∑ j, c.repr (P x) j ^ 2 = 0 := by
      simpa only [reductiveInvariantForm_apply, hK, centerDerivedProjection_apply_center,
        zero_add, pow_two] using hx (P x)
    have hPx : P x = 0 := by
      apply c.repr.injective
      ext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum j
        (Finset.mem_univ _)
      simpa only [map_zero, Finsupp.zero_apply] using
        (eq_zero_of_pow_eq_zero hj : c.repr (P x) j = 0)
    have hxorth : x ∈ (K).orthogonal ⊤ := by
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro y _
      have h := hx y
      simp only [reductiveInvariantForm_apply, hPx, map_zero, Finsupp.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero] at h
      exact (LieModule.traceForm_comm ℝ L L y x).trans h
    rw [killingOrthogonal_top_eq_center] at hxorth
    have hproj := centerDerivedProjection_apply_center (k := ℝ) ⟨x, hxorth⟩
    rw [hPx] at hproj
    exact congrArg Subtype.val hproj.symm
  refine ⟨hleft, fun y hy ↦ hleft y fun x ↦ ?_⟩
  exact ((reductiveInvariantForm_isSymm c).eq y x).trans (hy x)

/-- Every Lie automorphism fixing the center pointwise preserves the form. -/
theorem reductiveInvariantForm_apply_equiv (c : Basis κ ℝ Z) (e : L ≃ₗ⁅ℝ⁆ L)
    (he : ∀ z ∈ Z, e z = z) (x y : L) :
    reductiveInvariantForm c (e x) (e y) = reductiveInvariantForm c x y := by
  simp only [reductiveInvariantForm_apply, LieAlgebra.killingForm_of_equiv_apply,
    centerDerivedProjection_apply_equiv e he]

/-- The identification of vectors with covectors induced by the form. -/
def reductiveToDual (c : Basis κ ℝ Z) : L ≃ₗ[ℝ] Module.Dual ℝ L :=
  (reductiveInvariantForm c).toDual (reductiveInvariantForm_nondegenerate c)

@[simp] theorem reductiveInvariantForm_symm_apply (c : Basis κ ℝ Z) (ξ : Module.Dual ℝ L) (y : L) :
    reductiveInvariantForm c ((reductiveToDual c).symm ξ) y = ξ y :=
  LinearMap.BilinForm.apply_toDual_symm_apply ξ y

/-- Under the form, the annihilator of the range of `e - 1` is the fixed space of `e`. -/
theorem reductiveToDual_symm_apply_fixed_iff (c : Basis κ ℝ Z) (e : L ≃ₗ⁅ℝ⁆ L)
    (he : ∀ z ∈ Z, e z = z) (ξ : Module.Dual ℝ L) :
    e ((reductiveToDual c).symm ξ) = (reductiveToDual c).symm ξ ↔
      ξ ∈ (LinearMap.range (e.toLinearMap - LinearMap.id)).dualAnnihilator := by
  let x := (reductiveToDual c).symm ξ
  change e x = x ↔ _
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro hx w hw
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hw
    have hinv := reductiveInvariantForm_apply_equiv c e he x y
    rw [hx] at hinv
    rw [← hy]
    change ξ (e y - y) = 0
    rw [map_sub, ← reductiveInvariantForm_symm_apply c ξ (e y),
      ← reductiveInvariantForm_symm_apply c ξ y]
    exact sub_eq_zero.mpr hinv
  · intro h
    apply sub_eq_zero.mp
    apply (reductiveInvariantForm_nondegenerate c).1
    intro z
    obtain ⟨y, rfl⟩ := e.surjective z
    have hy := h _ (LinearMap.mem_range_self (e.toLinearMap - LinearMap.id) y)
    change ξ (e y - y) = 0 at hy
    change ((reductiveInvariantForm c) (e x - x)) (e y) = 0
    rw [map_sub, LinearMap.sub_apply, reductiveInvariantForm_apply_equiv c e he]
    change reductiveInvariantForm c ((reductiveToDual c).symm ξ) y -
      reductiveInvariantForm c ((reductiveToDual c).symm ξ) (e y) = 0
    rw [reductiveInvariantForm_symm_apply, reductiveInvariantForm_symm_apply]
    exact sub_eq_zero.mpr (sub_eq_zero.mp (by simpa only [map_sub] using hy)).symm

end

end Langlands.Algebra
