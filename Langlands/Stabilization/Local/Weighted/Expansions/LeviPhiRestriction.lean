import Langlands.Stabilization.Local.Weighted.Expansions.AlmostRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.PhiRestriction
import Langlands.Stabilization.Local.Weighted.HeightLatticeStatement
import Langlands.Stabilization.Local.Weighted.LeviHeightStatement
import Langlands.Stabilization.Local.WeightedPadic.HeightCoordinates

/-! # The restriction square in the height coordinates of the Levi -/

noncomputable section
open MeasureTheory CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open Spectral WeightedPadic
open scoped Endoscopy.SimultaneousTransfer.PointInstances Spectral
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M H R : SourceSpace F}
  {L : SourceLevi X M} {K : SourceLevi H R}

/-- A realization of the weighted character map with the original orbital
forms and a lattice basis for the Levi height image. -/
structure LeviSpectrum (L : SourceLevi X M) where
  n : ℕ
  e : HeightImage M.α ≃+ heightLattice n
  I : Type
  S : WeightedSpectrum (orbitalCoordinates e (sourceChart M) 0) (rationalPoints X.G) I
  σ : Measure (RealTorus (heightLattice n))
  [haar : σ.IsAddHaarMeasure]
  [prob : IsProbabilityMeasure σ]
  unique : ∃! Φ, S.Represents σ (twistedHeight X.α) (leviHeight L.L ∘ e.symm) Φ

attribute [instance] LeviSpectrum.haar LeviSpectrum.prob

namespace LeviSpectrum

variable (A : LeviSpectrum L)

def coords : PhiCoordinates where
  G := rationalPoints X.G
  M := rationalPoints M.G
  B := HeightImage X.α
  C := twistedHeight X.α
  V := Fin A.n → ℝ
  Λ := heightLattice A.n
  D := heightCoordinates (twistedHeight M.α) A.e 0
  p := leviHeight L.L ∘ A.e.symm
  «ι» := Regular M.α
  O := orbitalCoordinates A.e (sourceChart M) 0
  I := A.I
  S := A.S
  σ := A.σ
  unique := A.unique

def almostPhi : (twistedHeight X.α).ac →ₗ[ℂ] (sourceChart M).almost.Q :=
  (restoreClass A.e (sourceChart M) 0).comp A.coords.φ

def compactPhi : X.tests.Test →ₗ[ℂ] (sourceChart M).almost.Q :=
  onCompact A.e (sourceChart M) 0 (twistedHeight X.α) A.coords.φ

def heightMap (B : LeviSpectrum K) {P : TestRestriction M R} (b : HeightInclusion P) :
    A.coords.Λ ↪ B.coords.Λ :=
  (A.e.symm.toEquiv.toEmbedding.trans b.embed).trans B.e.toEquiv.toEmbedding

end LeviSpectrum

/-- Only compact spectral inversion and pointwise inclusion diagrams are
required here. The almost compact restriction maps are constructed. -/
structure LeviPhiRestriction (A : LeviSpectrum L) (B : LeviSpectrum K)
    (D : TestRestriction X H) (P : TestRestriction M R) where
  ambient : HeightInclusion D
  levi : HeightInclusion P
  commute : ∀ m, D.j (L.L.chart.j m) = K.L.chart.j (P.j m)
  axes : TwistAxes B.coords.Λ
  modelMeasure : axes.dt = B.coords.σ
  quotient : axes.Q ≃ᵐ RealTorus A.coords.Λ
  sourceMeasure : MeasurePreserving quotient axes.dq A.coords.σ
  twists : A.I → axes.Character → B.I
  weighted : ∀ i x f, axes.Matches (X := A.coords) (H := B.coords) quotient x (A.heightMap B levi x)
    (fun t => A.S.weighted i t (D.test f)) (fun κ t => B.S.weighted (twists i κ) t f)
  trace : ∀ i x q, axes.Matches (X := A.coords) (H := B.coords) quotient x (A.heightMap B levi x)
    (fun t => A.S.trace i t (P.res q)) (fun κ t => B.S.trace (twists i κ) t q)

/-- The height identity and the two restriction squares. -/
def LeviPhiRestriction.Commutes {A : LeviSpectrum L} {B : LeviSpectrum K}
    {D : TestRestriction X H} {P : TestRestriction M R} (U : LeviPhiRestriction A B D P) : Prop :=
    (∀ y, U.ambient.embed (leviHeight L.L y) = leviHeight K.L (U.levi.embed y)) ∧
    ∃ (a : AlmostRestriction D) (b : AlmostRestriction P),
      a.Compatible U.ambient ∧ b.Compatible U.levi ∧
      (∀ f, A.almostPhi (a.test f) = b.res (B.almostPhi f)) ∧
      ∀ f, A.compactPhi (D.test f) = b.res (B.compactPhi f)

/-- Compatibility of the affine Levi projections and the two realizations
of the restriction square with the original Haar coordinates. -/
def LeviPhiRestrictionStatement : Prop :=
  HeightCoordinatesStatement.{0,0,0,0,0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M H R : SourceSpace F}
    {L : SourceLevi X M} {K : SourceLevi H R} (A : LeviSpectrum L) (B : LeviSpectrum K)
    (D : TestRestriction X H) (P : TestRestriction M R) (U : LeviPhiRestriction A B D P),
    A.S.TraceSeparates → U.Commutes

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.LeviPhiRestrictionStatement
