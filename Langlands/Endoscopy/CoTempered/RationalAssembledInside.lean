import Langlands.Endoscopy.CoTempered.RationalConnectedBlocks
import Langlands.Endoscopy.CoTempered.RationalAssembledAssignment

/-! # Assembled opposite induction from a Levi in the identity component -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization.OppositeChart
open GroupScheme Group.RelativeWeylIndexing Aubert.General Aubert.General.RationalPointFamily
  Aubert.Twisted Aubert.Twisted.IndexTwo Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G} {M : Subgroup G}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {E : RationalRealization F K.toSubgroup} {R Q : IndexTwo.Parabolic K M}
    (P : E.OppositeChart R Q) {D : IndexTwo K.toSubgroup}
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family) (hM : M ≤ K.toSubgroup)

open SmoothRep

/-- Opposite induction for a connected parabolic, natural in arbitrary
finite-length Levi coefficients. -/
def assembledInside :
    (finiteLengthProperty.{u,max (u+1) v} M).ι ⋙
        normalizedInductionFunctor R.dec R.closed ⋙ m.assembled.{u,v} ≅
      (finiteLengthProperty.{u,max (u+1) v} M).ι ⋙ (P.insideLevi hM).aubertFunctor ⋙
        normalizedInductionFunctor Q.dec Q.closed := by
  let p := (P.insideLevi hM).connectedDecomposition.{u,v}
  refine glueComparisons.{u,v} p (normalizedInductionFunctor R.dec R.closed ⋙ m.assembled.{u,v})
    ((P.insideLevi hM).aubertFunctor ⋙ normalizedInductionFunctor Q.dec Q.closed)
    (finiteLengthProperty M) (fun i => P.insideRank.{u,v} i.val hM) ?_ ?_
  · intro i X
    exact P.data.inductionRank_of_rank.{u,v} (subgroupOfContinuousEquiv hM)
      (blockFunctor_preservesFiniteLength p i X.obj X.property) (blockObject_mem p i X.obj)
  · intro i
    let U := (P.insideRank.{u,v} i.val hM).ι
    exact m.assembledOn (P.ambientIndex i) (U ⋙ normalizedInductionFunctor R.dec R.closed)
      (fun X => (P.inside_restrictionRank m hM X.property).2) ≪≫
        P.insideIso m i.val hM rationalAubertOppositeInduction.{u,v}

/-- Use the given connected Aubert model on the Levi, with no character
correction on the opposite induction. -/
def assignedAssembledInside {A Y : SmoothRep.{0,u,max (u+1) v} ℂ M} (hA : A.HasFiniteLength)
    (e : (P.insideLevi hM).aubertFunctor.{u,v}.obj A ≅ Y) :
    E.AssembledComparison.{u,v} C 1 (R.ind A) (Q.ind Y) where
  matchesFamily := m
  source := P.standardFinite D hA
  trivial := fun _ _ => rfl
  openKernel := by simp
  iso := (P.assembledInside m hM).app ⟨A, hA⟩ ≪≫
    (normalizedInductionFunctor Q.dec Q.closed).mapIso e ≪≫ (twistOneIso (by simp) (Q.ind Y)).symm

end Langlands.Endoscopy.CoTempered.RationalRealization.OppositeChart
