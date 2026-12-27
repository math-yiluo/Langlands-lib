import Langlands.Stabilization.Local.Weighted.SpectralPhi
import Langlands.Stabilization.Local.Weighted.Expansions.LeviPhiRestriction
import Langlands.Stabilization.Local.TwistedGeometric

/-! # The measured source row with the spectral maps of the proper Levis -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer HarmonicAnalysis
open Endoscopy.Weighted.OrbitalGerm WeightedPadic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}

def LeviSpectrum.Realized (S : LeviSpectrum L) : Prop :=
  ∃! Φ, S.P.spectrum.Represents S.σ (twistedHeight X.α) S.projection Φ

/-- Use exactly the same spectrum and measure for restriction of the Levi map. -/
def LeviSpectrum.restriction (S : LeviSpectrum L) (h : S.Realized) : Expansions.LeviSpectrum L where
  n := S.n
  e := S.e
  I := S.I
  S := S.P.spectrum
  σ := S.σ
  unique := h

/-- Data of the proper Levis before taking the difference with the point term. -/
structure ProperRows (L : SourceLevi X M) where
  Λ : Type
  [finite : Fintype Λ]
  levis : Λ → Intermediate L
  complete : ∀ Y : Intermediate L, ∃! l,
    Set.range (levis l).upper.L.chart.j = Set.range Y.upper.L.chart.j
  spectrum : ∀ l, LeviSpectrum (levis l).upper
  conditions : ∀ l, (spectrum l).Conditions
  lower : ∀ l, sourceGeom M →ₗ[ℂ] Dist (sourceChart (levis l).Y).almost
  components : ∀ l T, FiniteComponents (sourceChart (levis l).Y) (lower l T)

attribute [instance] ProperRows.finite

namespace ProperRows
variable (R : ProperRows L)

def Realized : Prop := ∀ l, (R.spectrum l).Realized

def phi (h : R.Realized) (l : R.Λ) :=
  ((R.spectrum l).restriction (h l)).compactPhi

def difference (h : R.Realized) (J : sourceGeom M →ₗ[ℂ] Distribution (rationalPoints X.G)) :=
  weightedDifference (L := fun l => (sourceChart (R.levis l).Y).almost) J (R.phi h) R.lower

def Descends (h : R.Realized) (J : sourceGeom M →ₗ[ℂ] Distribution (rationalPoints X.G)) : Prop :=
  ∀ d, X.tests.kernel ≤ LinearMap.ker (R.difference h J d)

def inputs (h : R.Realized) (J : sourceGeom M →ₗ[ℂ] Distribution (rationalPoints X.G))
    (hd : R.Descends h J) : InvariantInputs L where
  Λ := R.Λ
  levis := R.levis
  complete := R.complete
  J := J
  φ := R.phi h
  lower := R.lower
  components := R.components
  descends := hd

end ProperRows
end Langlands.Stabilization.Local.Weighted
