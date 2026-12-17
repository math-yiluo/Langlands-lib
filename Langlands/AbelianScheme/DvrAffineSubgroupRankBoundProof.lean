import Langlands.AbelianScheme.DvrAffineSubgroupRankBound
import Langlands.AbelianScheme.TateInjectiveSplitSemiabelian
import Langlands.GroupScheme.FiniteTypeIdentityComponent
import Langlands.GroupScheme.ReducedSubgroup
import Langlands.GroupScheme.ReducedBaseSmooth.DimensionBridge
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange
import Langlands.GroupScheme.GenericSubgroupClosure
import Langlands.GroupScheme.DvrGenericAffinenessProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.StabilizerFibreLocalDimensionProof
import Langlands.AlgebraicGeometry.RelativeDimensionSublevelOpennessProof

/-! # Bounding the generic affine dimension via the local dimension of the closure -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open CategoryTheory.Limits (pullback)
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.SchemeFiberGeometry

namespace Langlands.AbelianScheme

set_option maxHeartbeats 800000

namespace AffineRankBound

open GroupScheme

open Langlands.AlgebraicGeometry.AlgebraicSpace.StabilizerFibre (relativeTopologicalKrullDimAt_of_subsingleton)

/-- A smooth connected affine subgroup embeds into the kernel. -/
theorem connected_bound {k : Type u} [Field k]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    [Smooth H.X.hom] [IsAffineHom H.X.hom] [ConnectedSpace H.X.left]
    (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left]
    {A : AbelianScheme (Spec (CommRingCat.of k))} (q : G ⟶ A.toGrp) {t : ℕ}
    (ht : SmoothOfRelativeDimension t (GroupScheme.kernel q).X.hom) :
    topologicalKrullDim H.X.left ≤ (t : WithBot ℕ∞) := by
  have h : j.hom.hom ≫ q.hom.hom = 1 := by
    change (j ≫ q).hom.hom = 1
    rw [eq_one_of_smooth_connected_affine_of_proper (j ≫ q)]
    rfl
  let i := (kernelPointsEquiv q H.X).symm ⟨j.hom.hom, h⟩
  have hi : i ≫ (GroupScheme.kernelι q).hom.hom = j.hom.hom :=
    congrArg Subtype.val ((kernelPointsEquiv q H.X).apply_symm_apply ⟨j.hom.hom, h⟩)
  have : IsClosedImmersion (i.left ≫ (GroupScheme.kernelι q).hom.hom.left) := by
    rw [← Over.comp_left, hi]
    infer_instance
  have : IsClosedImmersion i.left :=
    IsClosedImmersion.of_comp_isClosedImmersion _ (GroupScheme.kernelι q).hom.hom.left
  have : Nonempty (GroupScheme.kernel q).X.left := Nonempty.map i.left inferInstance
  exact i.left.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans_eq
    (ReducedBaseSmooth.topologicalKrullDim_eq_of_smoothOfRelativeDimension k _
      (GroupScheme.kernel q).X.hom t)

/-- The reduced neutral component is open on underlying spaces, so there is a point
of the possibly nonreduced subgroup where the same dimension bound holds. -/
theorem exists_point {k : Type u} [Field k] [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left]
    {A : AbelianScheme (Spec (CommRingCat.of k))} (q : G ⟶ A.toGrp) {t : ℕ}
    (ht : SmoothOfRelativeDimension t (GroupScheme.kernel q).X.hom) :
    ∃ x : H.X.left, relativeTopologicalKrullDimAt H.X.hom x ≤ (t : WithBot ℕ∞) := by
  let C := finiteTypeIdentityComponent (reducedSubgroup H)
  let i := finiteTypeIdentityComponentι (reducedSubgroup H) ≫ reducedSubgroupι H
  have : Smooth C.X.hom := by
    rw [← Over.w (finiteTypeIdentityComponentι (reducedSubgroup H)).hom.hom]
    infer_instance
  have : IsClosedImmersion i.hom.hom.left := inferInstanceAs (IsClosedImmersion
    ((finiteTypeIdentityComponentι (reducedSubgroup H)).hom.hom.left ≫
      (reducedSubgroupι H).hom.hom.left))
  have ho : Topology.IsOpenEmbedding i.hom.hom.left := by
    refine ⟨i.hom.hom.left.isClosedEmbedding.isEmbedding, ?_⟩
    change IsOpen (Set.range ((finiteTypeIdentityComponentι (reducedSubgroup H)).hom.hom.left ≫
      ReducedSubgroup.redι H.X.left))
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact ReducedSubgroup.isOpen_image_redι _
      (IsOpenImmersion.isOpen_range (finiteTypeIdentityComponentι (reducedSubgroup H)).hom.hom.left)
  have : IsClosedImmersion (i ≫ j).hom.hom.left :=
    inferInstanceAs (IsClosedImmersion (i.hom.hom.left ≫ j.hom.hom.left))
  have hc : ConnectedSpace C.X.left :=
    IdentityComponent.FiniteType.connectedSpace_identityComponent (reducedSubgroup H)
  have : IsAffineHom C.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  obtain ⟨x⟩ := hc.toNonempty
  refine ⟨i.hom.hom.left x, ?_⟩
  rw [relativeTopologicalKrullDimAt_of_subsingleton, ← topologicalKrullDimAt_eq_of_isOpenEmbedding ho]
  exact (topologicalKrullDimAt_le x).trans (connected_bound (i ≫ j) q ht)

/-- Smooth dimension after a field extension determines relative dimension at every
point of the original scheme. -/
theorem geometric_dimension {K L : Type u} [Field K] [Field L]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    (b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) {d : ℕ}
    (hd : SmoothOfRelativeDimension d (pullback.snd f b)) (x : X) :
    relativeTopologicalKrullDimAt f x = (d : WithBot ℕ∞) := by
  obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := b) x
    (IsLocalRing.closedPoint L) (Subsingleton.elim _ _)
  rw [← hp, ← relativeTopologicalKrullDimAt_baseChange (IsPullback.of_hasPullback f b),
    relativeTopologicalKrullDimAt_of_subsingleton]
  exact fieldSmooth_topologicalKrullDimAt L _ (pullback.snd f b) d _

end AffineRankBound

open GroupScheme.GenericSubgroupClosure

theorem dvrAffineSubgroupRankBound : DvrAffineSubgroupRankBoundStatement.{u} := by
  intro R K _ _ _ _ _ _ G hf hc hs H j hj ha L _ b d hd k _ _ s A q t ht
  let C := closureGroup G j
  let β := Spec.algebraMap R K
  have hC : LocallyOfFiniteType C.X.hom := locallyOfFiniteType_closureOver G j
  have hη : IsAffineHom ((GroupScheme.baseChange β).obj C).X.hom := by
    let e := (genericToClosureIso G j).inv
    have : IsIso e.hom.hom := (Grp.forget _).map_isIso e
    have : IsIso e.hom.hom.left := (Over.forget _).map_isIso e.hom.hom
    rw [← Over.w e.hom.hom]
    infer_instance
  have hA : IsAffineHom C.X.hom :=
    (GroupScheme.dvrGenericAffineness R K C (flat_closureOver G j) hC
      (quasiCompact_closureOver G j) hη).mpr (isSeparated_closureOver G j)
  let u := (GroupScheme.baseChange s).map (closureInclusion G j)
  have : IsClosedImmersion u.hom.hom.left := MorphismProperty.of_isPullback
    (GroupScheme.RelativeIdentityComponent.overPullback_isPullback s
      (closureInclusion G j).hom.hom).flip (isClosedImmersion_inclusionOver G j)
  have : LocallyOfFiniteType ((GroupScheme.baseChange s).obj C).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd C.X.hom s))
  have : IsAffineHom ((GroupScheme.baseChange s).obj C).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd C.X.hom s))
  obtain ⟨z, hz⟩ := AffineRankBound.exists_point u q ht
  have hn : (relativeDimensionSublevel C.X.hom t).Nonempty := by
    refine ⟨pullback.fst C.X.hom s z, ?_⟩
    exact (relativeTopologicalKrullDimAt_baseChange
      (IsPullback.of_hasPullback C.X.hom s) z).symm.trans_le hz
  obtain ⟨x, hx⟩ := (projectionOver G j).left.denseRange.exists_mem_open
    (relativeDimensionSublevelOpenness_proof C.X.hom t) hn
  let iη : H.X.left ⟶ pullback C.X.hom β := (genericToClosureOver G j).left
  have : IsIso iη := isIso_genericToClosureOver_left G j
  have hw : iη ≫ pullback.snd C.X.hom β = H.X.hom :=
    Over.w (genericToClosureOver G j)
  have : LocallyOfFiniteType H.X.hom := by
    rw [← hw]
    infer_instance
  have he : (d : WithBot ℕ∞) = relativeTopologicalKrullDimAt C.X.hom ((projectionOver G j).left x) := by
    rw [← genericToClosureOver_left_fst]
    refine Eq.trans ?_ (relativeTopologicalKrullDimAt_baseChange
      (IsPullback.of_hasPullback C.X.hom β) (iη x))
    refine Eq.trans ?_ (relativeTopologicalKrullDimAt_open_source
      (pullback.snd C.X.hom β) iη x)
    rw [hw]
    exact (AffineRankBound.geometric_dimension H.X.hom b hd x).symm
  have hdt : (d : WithBot ℕ∞) ≤ (t : WithBot ℕ∞) := he.trans_le hx
  exact_mod_cast hdt

end Langlands.AbelianScheme
