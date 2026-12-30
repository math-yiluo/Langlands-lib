import Langlands.Endoscopy.CoTempered.RationalFullOpposite

/-! # Jacquet finiteness and unimodularity across the open subgroup -/

noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered
open Aubert.Twisted Aubert.General
universe u v

/-- The two radical and length hypotheses for normalized Jacquet comparison
follow from a common rational opposite chart on the open normal subgroup. -/
def InitialComponentLengthStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {K : OpenSubgroup G} {M : Subgroup G} [LocallyCompactSpace K.toSubgroup]
    [NonarchimedeanGroup K.toSubgroup] [K.toSubgroup.Normal] [K.toSubgroup.FiniteIndex]
    {E : RationalRealization F K.toSubgroup} {R Q : IndexTwo.Parabolic K M},
    E.OppositeChart R Q →
    (IsUnimodularModulus R.U R.closed ∧
      SmoothRep.PreservesFiniteLength (jacquetFunctor.{u,v} R.dec R.closed)) ∧
    (IsUnimodularModulus Q.U Q.closed ∧
      SmoothRep.PreservesFiniteLength (jacquetFunctor.{u,v} Q.dec Q.closed))

end Langlands.Endoscopy.CoTempered
