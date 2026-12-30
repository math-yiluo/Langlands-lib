import Langlands.Endoscopy.CoTempered.RationalAssembledLabels
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTwist
import Langlands.Representation.Smooth.IrreducibleCompositionFactors

/-! # Multiplicity transport for the two-component Aubert functor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted ComponentEuler
open MeasureTheory SmoothRep SmoothRep.FiniteLengthGrothendieckGroup
open SmoothRep.IrreducibleGrothendieckProof
open scoped CategoryTheory.MonObj
universe u v
set_option maxHeartbeats 1600000

/-- The assembled functor preserves finite length and exactness. With the full character
terms on simple objects, undoing the center character transports every coefficient,
including counts of individual extensions with the same restriction. -/
def InitialComponentCountsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : LocalGroup.{u}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots}
    (m : E.Matches C.family),
    ∃ (hl : PreservesFiniteLength m.assembled.{u,v})
      (hx : PreservesFiniteLengthShortExact m.assembled.{u,v}),
    ∀ (Z : CenterRanks) (M : L.AubertModels.{u,max (u+1) v}) (ν : Measure L.identity.toSubgroup)
      [ν.IsHaarMeasure] (ho : IsOpen ((Z.correction D).ker : Set L.X)),
      (∀ π, LabelTerms.{u,max (u+1) v,u} C M π (m.labelDegree.{u,v} π) Z ν) →
      let T := FiniteLengthGrothendieckGroup.twistEquiv.{0,u,max (u+1) v} (Z.correction D) ho
      let A := FiniteLengthGrothendieckGroup.map m.assembled.{u,v} hl hx
      (∀ x π, factorMap (T.symm (A x)) (M.dual π).val = factorMap x π.val) ∧
      ∀ (X Y : SmoothRep.{0,u,max (u+1) v} ℂ L.X),
        (restrictSubgroup L.identity.toSubgroup X).HasFiniteLength →
        (m.assembled.{u,v}.obj X).representation.Equiv
          (Langlands.twist (Z.correction D) Y.representation) →
        ∀ π n, HasJordanHolderMultiplicity X.obj (L.model π).obj n ↔
          HasJordanHolderMultiplicity Y.obj (L.model (M.dual π)).obj n

end Langlands.Endoscopy.CoTempered
