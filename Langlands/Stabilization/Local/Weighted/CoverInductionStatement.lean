import Langlands.Stabilization.Local.Weighted.CoverAlmostStatement
import Langlands.Stabilization.Local.Weighted.CoverProjectionStatement

/-! # The two central covering maps on induced geometric distributions -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

namespace CentralCoverChart

/-- Finiteness and location of the rational orbits swept out by induction
from a finite collection of Levi orbits in the chosen neighborhood. -/
def InductionOrbits {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : SourceSpace F} (L : SourceLevi G M)
    (V : Set (rationalPoints G.G)) (W : Set (rationalPoints M.G)) : Prop :=
  ∀ O ⊆ W, FiniteOrbits (rationalTwist M.α) O →
    ∃ P ⊆ V, FiniteOrbits (rationalTwist G.α) P ∧
      ∀ m ∈ O, ∀ (u : L.L.chart.U) (k : L.L.chart.K),
        (rationalTwist G.α).conj k.val ((rationalTwist G.α).right (L.L.chart.j m) u.val) ∈ P

end CentralCoverChart
open CentralCoverChart

/-- MW III.3.2, both commutations with induction in the given Haar coordinates. -/
def CoverInductionLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S M N : SourceSpace F}
    (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N) (laws : DescentLaws.{0}),
    C.LeviPassage D L K → C.RegularPassage → D.RegularPassage →
    (∃ V, D.Representatives V) → HasCuts G C.downstairs → HasCuts S C.upstairs →
    InductionOrbits L C.downstairs D.downstairs → InductionOrbits K C.upstairs D.upstairs →
    ∃ (I : geomIn M D.downstairs →ₗ[ℂ] geomIn G C.downstairs)
      (J : geomIn N D.upstairs →ₗ[ℂ] geomIn S C.upstairs),
      (∀ δ, (I δ).val = δ.val.comp (L.constant laws)) ∧
      (∀ δ, (J δ).val = δ.val.comp (K.constant laws)) ∧
      (∀ δ (a : almostGeom M) (b : almostGeom G),
        restrictGeom M a = ambient M D.downstairs δ →
        restrictGeom G b = ambient G C.downstairs (I δ) →
        ∀ x y, AlmostConstant L laws x y → b.val x = a.val y) ∧
      ∀ (T : C.Passage) (U : D.Passage),
        (C.includeImage.comp T.forward).comp J = I.comp (D.includeImage.comp U.forward) ∧
        T.reverse.comp I = J.comp U.reverse

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.InductionOrbits
#check Langlands.Stabilization.Local.Weighted.CoverInductionLaws

end Langlands.Stabilization.Local.Weighted
