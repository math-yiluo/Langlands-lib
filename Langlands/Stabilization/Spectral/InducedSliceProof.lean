import Langlands.Stabilization.Spectral.InducedSlice
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.Global.AdelicInducedL2Inner
import Langlands.Global.AdelicGroupHaarMeasure
import Langlands.Global.AdelicSplitCentreUnitaryCharacter
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Central translation in the induced Hilbert space -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.RationalPullback

namespace Langlands.Stabilization.Spectral

private theorem centralLift {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)
    (z : AdelicGroupPoints F G) (hz : z ∈ RestrictionSplitCentre.canonicalSubgroup F G) :
    ∃ a ∈ RestrictionSplitCentre.canonicalSubgroup F M,
      map F X.P G X.p (map F M X.P X.l a) = z ∧
      parameterPower F X.P (halfModulusParameter F X.P) (map F M X.P X.l a) = 1 := by
  let Z := RestrictionSplitCentre.canonicalTorus F G
  let i : Z.toGrp ⟶ G := RestrictionSplitCentre.canonicalComponent F G
  have hi : IsSplitComponent i := RestrictionSplitCentre.isSplitComponent_canonicalComponent F G
  have hZ : IsSplitTorus Z.toGrp := hi.1.1.1
  let : IsAffineHom Z.toGrp.X.hom := hZ.isAffineHom
  let : IsAffine Z.toGrp.X.left := isAffine_of_isAffineHom Z.toGrp.X.hom
  rw [RestrictionSplitCentre.canonicalSubgroup_eq_imageSubgroup] at hz
  obtain ⟨x, hx, hxz⟩ := hz
  have he : map F Z.toGrp G i x = z := hxz
  obtain ⟨ζ, _, _, hlev⟩ := X.r.isCompatible.realization
  let χ := CommGroupScheme.groupHom ζ ≫ X.r.data.i
  have hcl := X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup
  let := hcl.mono
  let : Mono (X.l ≫ X.p).hom.hom := Over.mono_of_mono_left _
  let : Mono X.p.hom.hom := Over.mono_of_mono_left _
  have hj : (Dynamic.centralizer χ).IsRepresentedBy (X.l ≫ X.p) := ⟨inferInstance, hlev⟩
  let j := Dynamic.centralizerFactor χ hj i hi.1.2
  have hji : j ≫ X.l ≫ X.p = i := Dynamic.centralizerFactor_comp χ hj i hi.1.2
  have hjc : IsCentral j := Dynamic.isCentral_centralizerFactor χ hj i hi.1.2
  refine ⟨map F Z.toGrp M j x, ?_, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := X.r.isCompatible.splitComponent.exists_factor hZ hjc
    rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup X.r.isCompatible.splitComponent]
    refine ⟨PositiveRealTorus.pointMap F Z.toGrp X.A.toGrp (Adeles F) f x,
      PositiveRealTorus.map_intrinsicSubgroup_le F Z X.A (Additive.ofMul f) ⟨x, hx, rfl⟩, ?_⟩
    rw [← hf]
    rfl
  · rw [← he, ← hji]
    simp only [map_apply, GroupScheme.affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  · have hjl : map F M X.P X.l (map F Z.toGrp M j x) = map F Z.toGrp X.P (j ≫ X.l) x := by
      simp only [map_apply, GroupScheme.affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
    have h : IsCentral ((j ≫ X.l) ≫ X.p) := by rw [Category.assoc, hji]; exact hi.1.2
    rw [hjl]
    exact parameterPower_halfModulus_map_of_isCentral h x

set_option maxHeartbeats 600000 in
/-- Separability and triviality along the lifted fixed heights. -/
theorem inducedSlice : InducedSliceStatement := by
  intro F _ _ G _ _ _ D M _ _ X
  constructor
  · let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
    have : SFinite X.measure := by unfold InducingParabolic.measure inducedL2Measure; infer_instance
    have : SecondCountableTopology (Lp ℂ 2 X.measure) := by infer_instance
    infer_instance
  intro ξ Γ Y z hz hξ y
  obtain ⟨a, ha, haz, hδ⟩ := centralLift X z hz
  have heq : Set.EqOn (characterTwist Y.ρ ξ z) id Y.R.forms := by
    intro x hx
    have hx' := Y.R.invariant z x hx
    have key : Y.R.eval ⟨_, hx'⟩ = Y.R.eval ⟨x, hx⟩ := by
      rw [Y.R.equivariant z ⟨x, hx⟩]
      apply Subtype.ext
      funext g
      change (Y.R.eval ⟨x, hx⟩).val (g * z) = (Y.R.eval ⟨x, hx⟩).val g
      rw [Subgroup.mem_center_iff.mp (RestrictionSplitCentre.canonicalSubgroup_le_center F G hz) g]
      have h := Y.model.central ⟨x, hx⟩ a ha g
      dsimp only at h
      simp only [haz, hξ, hδ, Circle.coe_one, one_mul] at h
      exact h
    exact congrArg Subtype.val (Y.R.injective key)
  exact congrFun (Continuous.ext_on Y.R.dense
    (continuous_of_norm_eq _ (norm_characterTwist Y.right.norm ξ) z) continuous_id heq) y

end Langlands.Stabilization.Spectral
