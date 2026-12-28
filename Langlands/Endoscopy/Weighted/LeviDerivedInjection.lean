import Langlands.Endoscopy.Weighted.AmbientTorusComplex
import Langlands.GroupScheme.SimplyConnected.CoverDynamicLift
import Langlands.GroupScheme.SimplyConnected.SplitTorusCentralizerDerivedProof
import Langlands.GroupScheme.Rational.TorusCentralizerImage

/-! # The derived group of the covering Levi -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted.TorusAbelianization
open GroupScheme GeometricLie GaloisPointComparison
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

variable {F : Type} [Field F] {S G : GroupScheme (Spec (CommRingCat.of F))}
    (c : AlgebraicFundamentalGroup.Choice F S)

/-- A cocharacter may have a kernel. Its dominant split torus image
has the same centralizer, so the simply connectedness theorem applies. -/
theorem simplyConnected_of_centralizer (h : IsSimplyConnected G)
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) {i : S ⟶ G}
    (hi : (Dynamic.centralizer ψ).IsRepresentedBy i) : IsSimplyConnected c.derived := by
  let := h.isSemisimple.isConnectedReductive.isAffineHom
  let d := isSplitTorus_gm.dominantFactorization ψ
  rw [dynamicCentralizer_eq_torusCentralizer_image ψ d] at hi
  exact splitTorusCentralizerDerivedSimplyConnected F G h d.image d.inclusion d.isSplitSubtorus
    S i hi c.derived c.derivedInclusion c.isCover.isDerivedSubgroup

/-- This applies also when the covering Levi has been identified by
an isomorphism with the full inverse image of a Levi. -/
theorem simplyConnected_of_preimage {A H M P : GroupScheme (Spec (CommRingCat.of F))}
    {d : A ⟶ G} {π : H ⟶ A} (h : IsSimplyConnectedDerivedCover d π)
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) {j : M ⟶ G}
    (hj : (Dynamic.centralizer ψ).IsRepresentedBy j) {k : P ⟶ H}
    (hk : ((SubgroupFunctor.range j).comap (π ≫ d)).IsRepresentedBy k) (e : S ≅ P) :
    IsSimplyConnected c.derived := by
  have : Smooth G.X.hom := h.isConnectedReductive.smooth
  obtain ⟨ν,hν,-⟩ := CoverPreimage.exists_preimage_cocharacter h ψ hj hk
  apply simplyConnected_of_centralizer c h.isSimplyConnectedCover.isSimplyConnected
    (ν ≫ k) (i := e.hom ≫ k)
  refine ⟨?_,(SubgroupFunctor.range_iso_comp e k).trans hν.2⟩
  have : Mono k.hom.hom := hk.1
  rw [Grp.comp_hom_hom]
  infer_instance

/-- The covering map to the derived group is itself an isomorphism. -/
def derivedIso (h : IsSimplyConnected c.derived) : c.cover ≅ c.derived :=
  letI := h.central_isogeny_isIso c.cover c.covering
    c.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple
    c.isCover.isSimplyConnectedCover.isCentralIsogeny
  asIso c.covering

variable (K : Type) [Field K] [Algebra F K]

theorem projection_injective (h : IsSimplyConnected c.derived) :
    Function.Injective (projection K c) := by
  have : Mono c.derivedInclusion.hom.hom := c.isCover.isDerivedSubgroup.1.mono_overHom
  have : IsIso c.covering.hom.hom := (Grp.forget _).map_isIso (derivedIso c h).hom
  have : Mono (c.covering ≫ c.derivedInclusion).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  exact Rigid.QuotientMap.affinePointsTarget_injective _

/-- Pointwise commutators lift over the coefficient field itself. -/
theorem commutator_le_projection (h : IsSimplyConnected c.derived) :
    commutator (Points K S) ≤ (projection K c).range := by
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  rw [commutatorElement_def]
  obtain ⟨z,hz⟩ := c.isCover.isDerivedSubgroup.containsCommutators _ x y
  let e := derivedIso c h
  refine ⟨z ≫ e.inv.hom.hom,?_⟩
  change (z ≫ e.inv.hom.hom) ≫ (e.hom ≫ c.derivedInclusion).hom.hom = _
  rw [Category.assoc,← Grp.comp_hom_hom,e.inv_hom_id_assoc]
  exact hz

end Langlands.Endoscopy.Weighted.TorusAbelianization
