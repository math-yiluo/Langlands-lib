import Langlands.Endoscopy.Weighted.LeviPinningPullback
import Langlands.GroupScheme.SimplyConnected.SplitTorusCentralizerCoverPreimageProof
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelReduction
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne

noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviPinningSquare
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open scoped _root_.CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] {M G : GroupScheme (Spec (CommRingCat.of F))}
  (a : AlgebraicFundamentalGroup.Choice F M) (b : AlgebraicFundamentalGroup.Choice F G)
  {f : M ⟶ G}

local notation "J" => subgroupIntersection (b.covering ≫ b.derivedInclusion) f
local notation "s₁" => subgroupIntersectionFst (b.covering ≫ b.derivedInclusion) f
local notation "s₂" => subgroupIntersectionSnd (b.covering ≫ b.derivedInclusion) f

private theorem preimage_ext {D : GroupScheme (Spec (CommRingCat.of F))}
    (hD : IsConnectedReductive D) {x y : D ⟶ J} (h : x ≫ s₂ = y ≫ s₂) : x = y := by
  refine Limits.pullback.hom_ext ?_ h
  apply b.isCover.isSimplyConnectedCover.isCentralIsogeny.cancel_of_connectedReductive hD
  apply b.isCover.isDerivedSubgroup.isRepresentedBy.hom_ext
  change ((x ≫ s₁) ≫ b.covering) ≫ b.derivedInclusion =
    ((y ≫ s₁) ≫ b.covering) ≫ b.derivedInclusion
  simp only [Category.assoc, subgroupIntersection_condition]
  rw [← Category.assoc,h,Category.assoc]

/-- A derived lift through the Levi cover identifies that cover with
this particular derived subgroup, over the actual preimage. -/
private theorem derived_of_lift {D : GroupScheme (Spec (CommRingCat.of F))}
    (hD : IsSemisimple D) {d : D ⟶ J} (hd : IsDerivedSubgroup d)
    (w : D ⟶ a.cover) (hw : w ≫ a.covering ≫ a.derivedInclusion = d ≫ s₂) :
    IsDerivedSubgroup (intoPreimage a b f) := by
  have he : w ≫ intoPreimage a b f = d := by
    apply preimage_ext b hD.isConnectedReductive
    rw [Category.assoc,intoPreimage_snd,hw]
  have hc := a.isCover.isSimplyConnectedCover.isSimplyConnected
  have hid := hc.isSimplyConnectedDerivedCover_id.isDerivedSubgroup
  let g := hid.map hd (intoPreimage a b f)
  have hg : g ≫ d = intoPreimage a b f := by
    unfold g
    rw [IsDerivedSubgroup.map_comp, Category.id_comp]
  have hgw : g ≫ w = 𝟙 _ := by
    apply a.isCover.isSimplyConnectedCover.isCentralIsogeny.cancel_of_connectedReductive
      hc.isSemisimple.isConnectedReductive
    apply a.isCover.isDerivedSubgroup.isRepresentedBy.hom_ext
    rw [Category.id_comp,Category.assoc,Category.assoc,hw,← Category.assoc,hg,intoPreimage_snd]
  have hwg : w ≫ g = 𝟙 _ := by
    apply hd.isRepresentedBy.hom_ext
    rw [Category.assoc,hg,he,Category.id_comp]
  let e : a.cover ≅ D := ⟨g,w,hgw,hwg⟩
  rw [← hg]
  exact ⟨hd.1.iso_comp e, (SubgroupFunctor.range_iso_comp e d).trans hd.2⟩

variable {A : CommGroupScheme (Spec (CommRingCat.of F))} {z : A.toGrp ⟶ G}
    (hz : IsSplitSubtorus z) (hf : (torusCentralizer z).IsRepresentedBy f)
    (hcl : IsClosedSubgroup f)
include hz hf hcl

/-- The canonical map into the pullback is its derived subgroup inclusion. -/
theorem derived : IsDerivedSubgroup (intoPreimage a b f) := by
  have hc := b.isCover.isSimplyConnectedCover
  obtain ⟨_,_,M',j,p,_,hj,hM',hp,hr,_,⟨D,d,w,hd,hw⟩,_⟩ :=
    splitTorusCentralizerCoverPreimage F G _ _ _ _ b.isCover.isConnectedReductive
      b.isCover.isDerivedSubgroup hc.isSimplyConnected hc.isCentralIsogeny A z hz M f hf
      _ _ _ _ a.isCover _ _ a.isMaximal
  have hj' : ((SubgroupFunctor.range f).comap (b.covering ≫ b.derivedInclusion)).IsRepresentedBy j :=
    ⟨hj.1,hr⟩
  have hf' : (SubgroupFunctor.range f).IsRepresentedBy f := ⟨hf.1,rfl⟩
  have hs := hf'.comap_subgroupIntersectionFst hcl (b.covering ≫ b.derivedInclusion)
  let e := hj'.isoOfIsRepresentedBy hs
  have ee : e.hom ≫ s₁ = j := hj'.isoOfIsRepresentedBy_hom_comp hs
  have ep : e.hom ≫ s₂ = p := by
    apply hf.hom_ext
    rw [Category.assoc,← subgroupIntersection_condition,← Category.assoc,ee,hp]
  apply derived_of_lift a b (derivedSubgroupSemisimple F M' D d hM' hd)
    (hd.comp_iso_via_comap e) w
  rw [Category.assoc,ep,hw]

variable (K : Type) [Field K] [Algebra F K]
local notation "φ" => affinePointsTarget _ (intoPreimage a b f) (CommAlgCat.of F K)

theorem injective : Function.Injective φ := by
  have : Mono (intoPreimage a b f).hom.hom := (derived a b hz hf hcl).isRepresentedBy.1
  exact Rigid.QuotientMap.affinePointsTarget_injective _

theorem commutator_le : commutator (Points K J) ≤ (φ).range := by
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  rw [commutatorElement_def]
  exact (derived a b hz hf hcl).containsCommutators _ x y

/-- Canonical lift of every commutator product, over the point field itself. -/
def liftCommutator (hz : IsSplitSubtorus z) (hf : (torusCentralizer z).IsRepresentedBy f)
    (hcl : IsClosedSubgroup f) : commutator (Points K J) →* Points K a.cover :=
  (MonoidHom.ofInjective (injective a b hz hf hcl K)).symm.toMonoidHom.comp
    (Subgroup.inclusion (commutator_le a b hz hf hcl K))

theorem liftCommutator_apply (x : commutator (Points K J)) :
    φ (liftCommutator a b K hz hf hcl x) = x.val := by
  let y : (φ).range := ⟨x.val,commutator_le a b hz hf hcl K x.property⟩
  exact congrArg Subtype.val ((MonoidHom.ofInjective (injective a b hz hf hcl K)).apply_symm_apply y)

end Langlands.Endoscopy.Weighted.LeviPinningSquare
