import Langlands.Endoscopy.Weighted.DiagonalFunctionField
import Langlands.Endoscopy.Weighted.DiagonalSections

/-! # Both diagonal charts in a common function field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Filter

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n) {s r : Bool}
    (h : s ≠ r) (E : Type*) [Field E] [Algebra (P.rationalPatch r) E]
    [IsFractionRing (P.rationalPatch r) E]

theorem parameter_image_ne_zero :
    algebraMap (P.rationalPatch r) E (P.parameter r) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (P.parameter_ne_zero r)

/-- Evaluate functions regular on the overlap in the fraction field of one chart. -/
def overlapMap : P.Overlap r →+* E :=
  let _ := (P.restrictPatch r).toRingHom.toAlgebra
  have : IsLocalization.Away (P.parameter r) (P.Overlap r) := P.restrictPatch_localization r
  IsLocalization.Away.lift (P.parameter r) (g := algebraMap (P.rationalPatch r) E)
    (isUnit_iff_ne_zero.mpr (P.parameter_image_ne_zero E))

@[simp] theorem overlapMap_restrict (x : P.rationalPatch r) :
    P.overlapMap E (P.restrictPatch r x) = algebraMap (P.rationalPatch r) E x := by
  let _ := (P.restrictPatch r).toRingHom.toAlgebra
  have : IsLocalization.Away (P.parameter r) (P.Overlap r) := P.restrictPatch_localization r
  exact IsLocalization.Away.lift_eq (P.parameter r) (S := P.Overlap r)
    (g := algebraMap (P.rationalPatch r) E) (isUnit_iff_ne_zero.mpr (P.parameter_image_ne_zero E)) x

theorem restrictPatch_injective (r : Bool) : Function.Injective (P.restrictPatch r) := by
  intro x y hxy
  apply IsFractionRing.injective (P.rationalPatch r) (FractionRing (P.rationalPatch r))
  simpa only [overlapMap_restrict] using
    congrArg (P.overlapMap (r := r) (FractionRing (P.rationalPatch r))) hxy

theorem overlapMap_injective : Function.Injective (P.overlapMap (r := r) E) := by
  let _ := (P.restrictPatch r).toRingHom.toAlgebra
  have : IsLocalization.Away (P.parameter r) (P.Overlap r) := P.restrictPatch_localization r
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (P.parameter r))]
  intro x y
  change P.restrictPatch r x = P.restrictPatch r y ↔
    P.overlapMap E (P.restrictPatch r x) = P.overlapMap E (P.restrictPatch r y)
  rw [overlapMap_restrict, overlapMap_restrict, (IsFractionRing.injective _ _).eq_iff,
    (P.restrictPatch_injective r).eq_iff]

/-- Embed the opposite chart via the transition over the punctured parameter line. -/
def otherChart : P.rationalPatch s →+* E :=
  (P.overlapMap E).comp ((P.transition h).toRingEquiv.toRingHom.comp (P.restrictPatch s).toRingHom)

theorem otherChart_injective : Function.Injective (P.otherChart h E) :=
  (P.overlapMap_injective (r := r) E).comp
    ((P.transition h).injective.comp (P.restrictPatch_injective s))

theorem otherChart_parameter :
    algebraMap (P.rationalPatch r) E (P.parameter r) * P.otherChart h E (P.parameter s) = 1 := by
  have ht := congrArg (P.overlapMap E) (P.transition_parameter h)
  rw [map_mul, overlapMap_restrict, map_one] at ht
  exact ht

theorem otherChart_constant (c : k) :
    P.otherChart h E (algebraMap k (P.rationalPatch s) c) =
      algebraMap (P.rationalPatch r) E (algebraMap k (P.rationalPatch r) c) := by
  change P.overlapMap E (P.transition h (P.restrictPatch s _)) = _
  rw [AlgHom.commutes, AlgEquiv.commutes, ← (P.restrictPatch r).commutes, overlapMap_restrict]

theorem glues_iff_otherChart (m : ℕ) (x : P.rationalPatch s) (y : P.rationalPatch r) :
    P.Glues h m x y ↔ algebraMap (P.rationalPatch r) E y =
      P.otherChart h E x * algebraMap (P.rationalPatch r) E (P.parameter r) ^ m := by
  rw [Glues, ← (P.overlapMap_injective (r := r) E).eq_iff, map_mul, map_pow,
    overlapMap_restrict, overlapMap_restrict]
  rfl

theorem otherChart_eq_of_glues {m : ℕ} {x : P.rationalPatch s} {y : P.rationalPatch r}
    (hg : P.Glues h m x y) :
    P.otherChart h E x = algebraMap (P.rationalPatch r) E y * P.otherChart h E (P.parameter s) ^ m := by
  rw [(P.glues_iff_otherChart h E m x y).mp hg, mul_assoc, ← mul_pow,
    P.otherChart_parameter, one_pow, mul_one]

theorem otherChart_fraction :
    letI := (P.otherChart h E).toAlgebra
    IsFractionRing (P.rationalPatch s) E := by
  letI := (P.otherChart h E).toAlgebra
  have : FaithfulSMul (P.rationalPatch s) E :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (P.otherChart_injective h E)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := P.rationalPatch r) z
  obtain ⟨m, ⟨a, ha, _⟩, b, hb, _⟩ :=
    ((P.eventually_glues h.symm x 0).and (P.eventually_glues h.symm y 0)).exists
  refine ⟨a, b, ?_⟩
  change _ = P.otherChart h E a / P.otherChart h E b
  have h0 := (P.otherChart_injective h E).ne (P.parameter_ne_zero s)
  rw [map_zero] at h0
  rw [P.otherChart_eq_of_glues h E ha.symm, P.otherChart_eq_of_glues h E hb.symm,
    mul_div_mul_right _ _ (pow_ne_zero _ h0)]

end Langlands.Endoscopy.Weighted.DiagonalPencil
