import Langlands.Global.AdelicEisensteinModulusLine
import Langlands.Global.AdelicNestedParabolicParameterRestriction
import Langlands.Global.AdelicStandardRootFunctional
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityProof
import Langlands.GroupScheme.Rational.SplitCentralDirectionsConstruction

/-! # The modulus direction for a relative Eisenstein series -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints

variable {F : Type} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam I J) [IsAffine t.P.X.left] [LocallyOfFiniteType t.P.X.hom]

/-- The intrinsic modulus has a lift to an ambient character parameter whose restriction to
the maximal split torus lies in the ambient relative root span. -/
def RelativeEisensteinModulusDirectionStatement : Prop :=
  ∃ v : RealCharacterParameter F (fam.P I),
    fam.torusRestrictReal I v ∈ relativeRootSpanReal fam.i ∧
      realCharacterParameterPullback t.ambientParabolicHom v = parabolicModulusRealParameter F t.P

set_option maxHeartbeats 1300000 in
theorem relativeEisensteinModulusDirection : t.RelativeEisensteinModulusDirectionStatement := by
  let χ := Lie.adjointDeterminantCharacter t.P
  let u := parabolicModulusRealParameter F t.P
  let b := t.innerParabolicProjection
  let v := realCharacterParameterPullback b u
  let j := t.p ≫ fam.l J ≫ fam.p J
  let hG := fam.connectedReductive
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let Z := RestrictionSplitCentre.canonicalTorus F G
  let z := RestrictionSplitCentre.canonicalComponent F G
  let hz := RestrictionSplitCentre.isSplitComponent_canonicalComponent F G
  let : IsAffine Z.toGrp.X.left := hz.isAffine
  obtain ⟨f, hf, _, _⟩ := hz.exists_commFactor_of_isMaximalSplitTorus fam.maximalSplit
  let fG := CommGroupScheme.groupHom f
  let a := fam.torus I ≫ fam.l I
  have haJ : a ≫ t.inclusion = fam.torus J ≫ fam.l J :=
    (Category.assoc _ _ _).trans (fam.torus_comp_factor t.inclusion t.inclusion_comp)
  have hab : (a ≫ b) ≫ t.p = fam.torus J := by
    rw [Category.assoc, t.innerParabolicProjection_comp, ← Category.assoc, haJ,
      Category.assoc, t.section_projection, Category.comp_id]
  let c := fG ≫ a ≫ b
  have hc : c ≫ j = z := by
    change (fG ≫ (a ≫ b)) ≫ t.p ≫ fam.l J ≫ fam.p J = _
    rw [Category.assoc fG, ← Category.assoc (a ≫ b), hab, fam.torus_comp]
    exact hf
  let : Mono j.hom.hom := (t.parabolic.isClosedSubgroup.comp
    ((fam.isCompatible J).levi.isClosedSubgroup.comp
      (fam.isCompatible J).parabolic.isClosedSubgroup)).mono_overHom
  have hχ : characterRestrict c χ = 0 :=
    Lie.adjointDeterminantCharacter_restrict_eq_zero_of_isCentral t.P c
      (CoverPreimage.isCentral_of_comp_mono hz.isCentralSplitTorus.isCentral j c hc)
  have hker := (hz.restriction_kernels_eq_relativeRootSpans rootAnnihilatorCentrality
    fam.maximalSplit.isSplitSubtorus.1 f hf).2
  refine ⟨v, ?_, ?_⟩
  · rw [← hker, LinearMap.mem_ker]
    change rationalCharacterRestrictReal fG (rationalCharacterRestrictReal a
      (rationalCharacterRestrictReal b ((1 : ℝ) ⊗ₜ[ℤ] χ))) = 0
    simp only [rationalCharacterRestrictReal_tmul, ← AddMonoidHom.comp_apply, ← characterRestrict_comp]
    change (1 : ℝ) ⊗ₜ[ℤ] characterRestrict c χ = 0
    rw [hχ, TensorProduct.tmul_zero]
  · change ((realCharacterParameterPullback t.ambientParabolicHom).comp
      (realCharacterParameterPullback b)) u = u
    rw [← realCharacterParameterPullback_comp, t.ambientParabolicHom_comp_innerParabolicProjection,
      realCharacterParameterPullback_id, LinearMap.id_apply]

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
