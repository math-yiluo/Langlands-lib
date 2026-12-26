import Langlands.Stabilization.Local.Weighted.LocalRows
import Langlands.Stabilization.Local.Weighted.LeviHeight
import Langlands.Stabilization.Local.Weighted.HeightLatticeStatement
import Langlands.Stabilization.Local.CompactThetaExtension
import Langlands.Stabilization.Local.WeightedPadic.HeightCoordinates
import Langlands.Stabilization.Local.WeightedPadic.PaleyWienerRealization

/-! # Weighted character coefficients in the twisted source charts of II.1.6 -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer HarmonicAnalysis HarishChandraSchwartz
open Spectral WeightedPadic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X Y : SourceSpace F}

/-- Lattice coordinates based at the chosen Levi origin, with the probability
Haar measure on the imaginary torus. -/
structure SpectralFrame (Y : SourceSpace F) where
  n : ℕ
  e : HeightImage Y.α ≃+ heightLattice n
  σ : Measure (RealTorus (heightLattice n))
  [haar : σ.IsAddHaarMeasure]
  [prob : IsProbabilityMeasure σ]

attribute [instance] SpectralFrame.haar SpectralFrame.prob

/-- The spectral input for the map to one proper Levi. -/
structure LeviSpectrum (L : SourceLevi X Y) extends SpectralFrame Y where
  I : Type
  T : Type
  V : Type
  [add : AddCommGroup V]
  [module : Module ℂ V]
  P : TemperedModel.{0,0,0,0,0,0,0,0} (orbitalCoordinates e (sourceChart Y) 0)
    (rationalPoints X.G) I T V

attribute [instance] LeviSpectrum.add LeviSpectrum.module

namespace LeviSpectrum

variable {L : SourceLevi X Y} (S : LeviSpectrum L)

/-- The ambient height includes the translation by the image of the Levi origin. -/
def projection (x : heightLattice S.n) : HeightImage X.α :=
  leviHeight L.L (S.e.symm x)

/-- Analytic inputs before the localization and gluing of the weighted character. -/
def Conditions : Prop :=
  S.P.Regular ∧ S.P.FiniteAtLevel ∧ S.P.PaleyWiener ∧
  (∀ (j : S.T) (f : X.tests.Test),
    Nonempty ((S.P.orbit j).DescentSeries (fun x => S.P.J x f))) ∧
  S.P.spectrum.TraceSupport S.σ ∧
  S.P.spectrum.WeightedSupport S.σ (twistedHeight X.α) S.projection

/-- The trace coefficient of the actual height component equals the weighted
character coefficient of the original compact test. -/
def Matches (f : X.tests.Test) (q : (sourceChart Y).almost.Q) : Prop :=
  ∀ i y, S.P.spectrum.traceCoefficient S.σ i (S.e y) ((sourceChart Y).component y q) =
    S.P.spectrum.weightedCoefficient S.σ i (S.e y) f

/-- Construct the compact-input linear map from pointwise spectral characterization. -/
def phi (h : ∃ T : X.tests.Test →ₗ[ℂ] (sourceChart Y).almost.Q,
    ∀ f q, S.Matches f q ↔ q = T f) : X.tests.Test →ₗ[ℂ] (sourceChart Y).almost.Q :=
  h.choose

end LeviSpectrum
end Langlands.Stabilization.Local.Weighted
