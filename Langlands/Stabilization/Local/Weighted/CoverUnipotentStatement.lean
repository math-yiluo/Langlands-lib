import Langlands.Stabilization.Local.Weighted.CoverContractionStatement
import Langlands.Stabilization.Local.Weighted.CoverProjectionStatement
import Langlands.Analysis.Local.HaarLine

/-! # Restriction of the covering maps to unipotent distributions -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped TensorProduct Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Geometric distributions carried by rational unipotent orbits. -/
abbrev unip (X : SourceSpace F) := geomIn X {x | unipotentPoint x}

/-- The same space with its dual Haar line. -/
abbrev measuredUnip (X : SourceSpace F) :=
  (unip X) ⊗[ℂ] HaarLine.DualMes (rationalPoints X.G)

/-- Passage with the dual Haar lines in the fixed coordinates of the two sources. -/
def withMeasures {S G : SourceSpace F} (P : unip S →ₗ[ℂ] unip G) :
    measuredUnip S →ₗ[ℂ] measuredUnip G :=
  (HaarLine.distCoord G.D.dg (unip G)).symm.toLinearMap.comp
    (P.comp (HaarLine.distCoord S.D.dg (unip S)).toLinearMap)

end CentralCoverChart
open CentralCoverChart

/-- The split surjection of MW III.3.1, including the identification on points
used at the start of III.3.2. -/
def CoverUnipotentLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F}
    (C : CentralCoverChart G S), C.RegularPassage → (∃ U, C.Representatives U) →
    HasCuts G C.downstairs → HasCuts S C.upstairs →
    {x | unipotentPoint x} ⊆ C.upstairs → {y | unipotentPoint y} ⊆ contracting G →
    Set.BijOn C.proj {x | unipotentPoint x} {y | unipotentPoint y} ∧
    ∃ (P : unip S →ₗ[ℂ] unip G) (R : unip G →ₗ[ℂ] unip S),
      (∀ T : C.Passage,
        (∀ a : unip S, ∃ b : geomIn S C.upstairs,
          b.val = a.val ∧ (T.forward b).val = (P a).val) ∧
        (∀ b : unip G, ∃ a : geomIn G C.downstairs,
          a.val = b.val ∧ (T.reverse a).val = (R b).val ∧ T.reverse a ∈ T.isotypic)) ∧
      Function.Surjective P ∧ Function.RightInverse R P ∧
      Function.Surjective (withMeasures P) ∧ Function.RightInverse (withMeasures R) (withMeasures P)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.withMeasures
#check Langlands.Stabilization.Local.Weighted.CoverUnipotentLaws

end Langlands.Stabilization.Local.Weighted
