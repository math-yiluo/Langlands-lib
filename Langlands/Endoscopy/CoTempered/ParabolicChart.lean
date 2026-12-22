import Langlands.Endoscopy.CoTempered.ReorderFactors
import Langlands.Endoscopy.CoTempered.RationalTransport
import Langlands.Endoscopy.GenericIntertwining.Models
import Langlands.Representation.Aubert.Twisted.ConnectedLength
import Langlands.Representation.Aubert.General.InductionCarrierTransport
import Langlands.Representation.Category.UniverseLiftFinitenessProof

/-! # Normalized induction on a full parabolic from a connected rational chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open CategoryTheory
open scoped CategoryTheory.MonObj
universe g r

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open GroupScheme Aubert.General Aubert.General.RationalPointFamily Aubert.Twisted
  GenericIntertwining SmoothRep

variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : Type g} [Group G] [TopologicalSpace G]
  {K : OpenSubgroup G}

/-- A standard rational triple on the open subgroup, with the full radical
contained in that subgroup. The Levi need not be contained in it. -/
structure ParabolicChart (E : RationalRealization F K.toSubgroup) (D : Parabolic G) where
  s : Finset E.chart.Roots
  inside : D.N ≤ K.toSubgroup
  pointP : ∀ y, y ∈ parabolic E.chart.i E.chart.ν s ↔ (E.equiv y).val ∈ D.P
  pointM : ∀ y, y ∈ levi E.chart.i E.chart.ν s ↔ (E.equiv y).val ∈ D.M
  pointN : ∀ y, y ∈ unipotent E.chart.i E.chart.ν s ↔ (E.equiv y).val ∈ D.N

namespace ParabolicChart
variable {E : RationalRealization F K.toSubgroup} {D : Parabolic G} (C : E.ParabolicChart D)

private theorem identify {S : Subgroup E.chart.X} {T : Subgroup G}
    (h : ∀ y, y ∈ S ↔ (E.equiv y).val ∈ T) :
    T.subgroupOf K.toSubgroup = S.comap E.equiv.symm.toMonoidHom := by
  ext x
  change x.val ∈ T ↔ E.equiv.symm x ∈ S
  rw [h, E.equiv.apply_symm_apply]

include C in
theorem split : IsSemidirectDecomposition (D.P.subgroupOf K.toSubgroup)
    (D.M.subgroupOf K.toSubgroup) (D.N.subgroupOf K.toSubgroup) := by
  rw [identify C.pointP, identify C.pointM, identify C.pointN]
  exact E.standardDecomp C.s

def full : IndexTwo.Parabolic K D.M where
  P := D.P
  U := D.N
  dec := D.split
  closed := D.closed
  inside := C.inside
  dec₀ := C.split

/-- The restriction of the chart to the entire radical. -/
def radical : unipotent E.chart.i E.chart.ν C.s ≃ₜ* D.N :=
  (GroupTransport.subgroupEquiv E.equiv (P := D.N.subgroupOf K.toSubgroup) C.pointN).trans
    (subgroupOfContinuousEquiv C.inside)

include C in
theorem compactLimit : Jacquet.Localization.IsLimitOfCompactSubgroups D.N := by
  intro B hB
  obtain ⟨H, hH, h⟩ := standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    E.chart.i E.chart.ν standardCocharacter E.chart.reductive E.chart.maximal E.chart.generic
    C.s _ (hB.image C.radical.symm.continuous)
  refine ⟨H.map C.radical.toMonoidHom, hH.image C.radical.continuous, ?_⟩
  intro x hx
  exact ⟨C.radical.symm x, h ⟨x, hx, rfl⟩, C.radical.apply_symm_apply x⟩

variable [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]

/-- Both exactness and finite length on the intersection, before passage to the full group. -/
theorem intersectionFinite : ParabolicFiniteLength.{g,max (g+1) r} C.split
    (D.closed.preimage continuous_subtype_val) :=
  finite_of_equiv C.split (E.rationalDecomp C.s) E.equiv C.pointP C.pointM C.pointN _
    (E.rationalClosed C.s) (canonicalStandardParabolicFiniteLength.{g,r} E.chart.reductive
      E.chart.i E.chart.ν E.chart.maximal E.chart.generic dynamicInductionFiniteLength
      dynamicJacquetFiniteLength C.s)

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

include C in
/-- Normalized induction preserves finite length in every carrier universe. -/
theorem inductionFinite [K.toSubgroup.Normal] [K.toSubgroup.FiniteIndex] :
    PreservesFiniteLength (normalizedInductionFunctor.{g,r} D.split D.closed) := by
  apply C.full.preservesFiniteLength
  intro A hA
  exact (normalizedInduction_universeLift_hasFiniteLength_iff C.split _ A).mp
    (C.intersectionFinite.1 _ ((hasFiniteLength_universeLift_iff.{g+1} A).mpr hA))

omit [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup] in
include C in
theorem jacquetExact : PreservesFiniteLengthShortExact (jacquetFunctor.{g,r} D.split D.closed) :=
  jacquetFunctor_preservesShortExact D.split D.closed C.compactLimit

end ParabolicChart
end Langlands.Endoscopy.CoTempered.RationalRealization

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
open GenericIntertwining ECR.OccurrenceTest
universe u i o

set_option backward.isDefEq.respectTransparency.types false in
/-- Compare the sorted and first reordered columns using a rational chart
for the fine parabolic and finite length on its Levi. -/
theorem Presentations.sortedFactorsOfChart {X : StarData.{u,g,max g r,i,o}}
    [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
    {L : OpenSubgroup X.G} {b : ℕ+} {k : ℕ} {V : UpperSeries.{g,max g r} b k L}
    {e : Fin k → ℝ} (R : V.Presentations e) (he : V.GenericReordering e)
    {A : SortedModel X} {Q : Parabolic X.G} {C : A.Refined Q}
    (Z : SortedModel.Refined.Charts C (V.P₂.onLine e) V.w₂)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {K : OpenSubgroup X.G} [K.toSubgroup.Normal] [K.toSubgroup.FiniteIndex]
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {E : RationalRealization F K.toSubgroup} (D : E.ParabolicChart C.F)
    (hπ : C.π.HasFiniteLength) :
    HaveSameJordanHolderFactors (Rep.of A.P₂.act) (Rep.of ((V.P₁.onLine e).induced 0).act) :=
  R.sortedFactorsOfLevi he Z D.inductionFinite hπ

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
