import Langlands.Global.AdelicRelativeEisensteinModulusDirection
import Langlands.Global.AdelicRelativeEisensteinCompactContinuation
import Langlands.Global.AdelicNestedSplitParameterRestriction
import Langlands.Global.AdelicRelativeAmbientParameterProduct

/-! # The intrinsic modulus direction preserves the outer split exponent -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam I J) (h : I ≤ J)

local notation "t₀" => t.intrinsicPresentation h
local notation "P" => (fam.P I)

/-- Let `P' ⊂ M_J` be the intrinsic parabolic of the Levi of `P_J` corresponding to
`P_I ⊆ P_J`. If a real character parameter `v` of `P_I` restricts on `P'` to the
modulus parameter `2ρ_{P'}`, then `i v` restricts to zero on the split component
`A_J` of `P_J`: its nested split parameter vanishes. By linearity, adding a real
multiple of `i v` to a parameter of `P_I` leaves its nested split parameter unchanged. -/
def RelativeEisensteinModulusCentralRestrictionStatement : Prop :=
  let t' := t₀
  letI : IsAffine t'.P.X.left :=
    (fam.intrinsicStandardFamily J).affineP (fam.intrinsicStandardIndex J I h)
  letI : LocallyOfFiniteType t'.P.X.hom :=
    (fam.intrinsicStandardFamily J).finiteTypeP (fam.intrinsicStandardIndex J I h)
  ∀ v : RealCharacterParameter F P,
    realCharacterParameterPullback t'.ambientParabolicHom v = parabolicModulusRealParameter F t'.P →
    fam.nestedSplitParameter h (imaginaryParameter F P v) = 0

omit [NumberField F] in
set_option maxHeartbeats 1300000 in
theorem relativeEisensteinModulusCentralRestriction :
    t.RelativeEisensteinModulusCentralRestrictionStatement h := by
  intro v hv
  let t' := t₀
  let : IsAffine t'.P.X.left :=
    (fam.intrinsicStandardFamily J).affineP (fam.intrinsicStandardIndex J I h)
  let : LocallyOfFiniteType t'.P.X.hom :=
    (fam.intrinsicStandardFamily J).finiteTypeP (fam.intrinsicStandardIndex J I h)
  let : IsAffineHom (fam.A J).X.hom := (fam.isCompatible J).splitComponent.1.1.1.isAffineHom
  let : IsAffine (fam.A J).X.left := isAffine_of_isAffineHom (fam.A J).X.hom
  let a := fam.a J
  let b := CommGroupScheme.groupHom (fam.nestedSplitComponentHom h) ≫ fam.a I ≫ fam.l I
  let k := b ≫ t'.innerParabolicProjection
  have hinc : t'.inclusion = fam.nestedParabolicHom h := by
    let := (fam.isCompatible J).parabolic.isClosedSubgroup.mono
    let : Mono (fam.p J).hom.hom := Over.mono_of_mono_left _
    apply cancel_mono_of_left (fam.p J)
    rw [t'.inclusion_comp, fam.nestedParabolicHom_comp h]
  have hk : k ≫ t'.p = a := by
    have hb : b ≫ t'.inclusion = a ≫ fam.l J := by
      rw [hinc]
      simpa only [b, a, Category.assoc] using fam.nestedSplitComponentHom_parabolic_comp h
    change (b ≫ t'.innerParabolicProjection) ≫ t'.p = a
    rw [Category.assoc, t'.innerParabolicProjection_comp, ← Category.assoc, hb,
      Category.assoc, t'.section_projection, Category.comp_id]
  let : Mono t'.p.hom.hom := t'.parabolic.isClosedSubgroup.mono_overHom
  have hχ : characterRestrict k (Lie.adjointDeterminantCharacter t'.P) = 0 :=
    Lie.adjointDeterminantCharacter_restrict_eq_zero_of_isCentral t'.P k
      (CoverPreimage.isCentral_of_comp_mono (fam.isCompatible J).splitComponent.1.2 t'.p k hk)
  let mu := imaginaryParameter F t'.P (parabolicModulusRealParameter F t'.P)
  have hmu : imaginaryParameter F P v = parameterRestrict t'.innerParabolicProjection mu := by
    apply (fam.intrinsicNestedParameterEquiv h).injective
    rw [← t.parameterRestrict_intrinsicPresentation h (imaginaryParameter F P v),
      ← t.parameterRestrict_intrinsicPresentation h (parameterRestrict t'.innerParabolicProjection mu),
      t'.ambientParabolicHom_imaginaryParameter, hv]
    change mu = ((parameterRestrict t'.ambientParabolicHom).comp
      (parameterRestrict t'.innerParabolicProjection)) mu
    rw [← parameterRestrict_comp, t'.ambientParabolicHom_comp_innerParabolicProjection,
      parameterRestrict_id, LinearMap.id_apply]
  have hkmu : parameterRestrict k mu = 0 := by
    change parameterRestrict k (imaginaryParameter F t'.P (parabolicModulusRealParameter F t'.P)) = 0
    rw [← AdelicGroupPoints.imaginaryParameter_pullback]
    rw [parabolicModulusRealParameter, realCharacterParameterPullback_tmul, hχ, TensorProduct.tmul_zero, map_zero]
  rw [hmu]
  have he : parameterRestrict b (parameterRestrict t'.innerParabolicProjection mu) =
      parameterRestrict k mu := by
    change ((parameterRestrict b).comp (parameterRestrict t'.innerParabolicProjection)) mu = _
    rw [← parameterRestrict_comp]
  dsimp only [b] at he
  unfold nestedSplitParameter
  rw [LinearMap.comp_apply, he, hkmu, map_zero]

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
