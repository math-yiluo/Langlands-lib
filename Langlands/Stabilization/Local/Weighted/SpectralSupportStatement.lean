import Langlands.Stabilization.Local.Weighted.SpectralSupport

/-! # Height support and the ordinary trace on the Levi slice -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Spectral WeightedPadic LeviSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

def SpectralSupportLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X Y : SourceSpace F)
    (L : SourceLevi X Y) (S : LeviSpectrum L) (B : SpectralFrame X),
    (∀ m, (relativeChart L B).height (L.L.chart.j m) =
      S.relativeProjection B (S.e ((twistedHeight Y.α).height m))) ∧
    (∃ d : RealTorus (heightLattice B.n) →+ RealTorus (heightLattice S.n),
      Continuous d ∧ DualProjection (S.relativeProjection B) d) ∧
    (∀ π : S.I → PadicTraceBound.Unitary.{0} Y, S.RealizesTraces π →
      S.P.spectrum.TraceSupport S.σ ∧
      (∀ i y (q : (sourceChart Y).almost.Q),
        S.P.spectrum.traceCoefficient S.σ i (S.e y) ((sourceChart Y).component y q) =
          Schwartz.classCoefficient (sourceChart Y) (π i).trace q y) ∧
      ∀ f q, S.Matches f q ↔ ∀ i y,
        Schwartz.classCoefficient (sourceChart Y) (π i).trace q y =
          S.P.spectrum.weightedCoefficient S.σ i (S.e y) f) ∧
    (HeightSupportStatement.{0,0,0,0,0,0} →
      ∀ d, DualProjection (S.relativeProjection B) d → S.P.Regular →
      (∀ i, CentralEquivariant (relativeChart L B) d (S.P.spectrum.weighted i)) →
      S.P.spectrum.WeightedSupport S.σ (twistedHeight X.α) S.projection)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.SpectralSupportLaws
