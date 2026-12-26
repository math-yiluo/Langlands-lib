import Langlands.Stabilization.Local.Weighted.Expansions.TwistIntegral

/-! # Restriction of the weighted character map in height coordinates -/

noncomputable section
open MeasureTheory

namespace Langlands.Stabilization.Local.Weighted.Expansions
open HarmonicAnalysis Spectral WeightedPadic
open scoped Spectral

/-- The two height charts and spectrum of one weighted character map. -/
structure PhiCoordinates where
  G : Type
  [groupG : Group G]
  [topG : TopologicalSpace G]
  [tgG : IsTopologicalGroup G]
  [hausG : T2Space G]
  [lcG : LocallyCompactSpace G]
  [tdG : TotallyDisconnectedSpace G]
  M : Type
  [groupM : Group M]
  [topM : TopologicalSpace M]
  [tgM : IsTopologicalGroup M]
  [hausM : T2Space M]
  [lcM : LocallyCompactSpace M]
  [tdM : TotallyDisconnectedSpace M]
  B : Type
  [addB : AddCommGroup B]
  C : HeightChart G B
  V : Type
  [addV : AddCommGroup V]
  [realV : Module ℝ V]
  Λ : AddSubgroup V
  D : HeightChart M Λ
  p : Λ → B
  ι : Type
  O : OrbitalChart D ι
  I : Type
  S : WeightedSpectrum O G I
  σ : Measure (RealTorus Λ)
  [haar : σ.IsAddHaarMeasure]
  [prob : IsProbabilityMeasure σ]
  unique : ∃! Φ, S.Represents σ C p Φ

attribute [instance] PhiCoordinates.groupG PhiCoordinates.topG PhiCoordinates.tgG
  PhiCoordinates.hausG PhiCoordinates.lcG PhiCoordinates.tdG PhiCoordinates.groupM
  PhiCoordinates.topM PhiCoordinates.tgM PhiCoordinates.hausM PhiCoordinates.lcM
  PhiCoordinates.tdM PhiCoordinates.addB PhiCoordinates.addV PhiCoordinates.realV
  PhiCoordinates.haar PhiCoordinates.prob

def PhiCoordinates.φ (X : PhiCoordinates) :=
  X.S.weightedCharacterPhi X.σ X.C X.p X.unique

/-- Compare the phased integrands on the quotient torus. A choice of lift
can shift a scalar between the phase and the unphased character. -/
def TwistAxes.Matches {X H : PhiCoordinates} (A : TwistAxes H.Λ)
    (ρ : A.Q ≃ᵐ RealTorus X.Λ) (x : X.Λ) (y : H.Λ) (T : RealTorus X.Λ → ℂ)
    (J : A.Character → RealTorus H.Λ → ℂ) : Prop :=
  ∃ W : A.Q → ℂ, (∀ q, phase (-x) (ρ q) * T (ρ q) = phase (-y) (A.lift q) * W q) ∧
    A.Inversion y W J

/-- Compatibility with compact components and the pointwise inversion
inputs for weighted characters and Levi traces, respectively. -/
structure PhiRestriction (X H : PhiCoordinates) where
  test : SchwartzBruhat H.G →ₗ[ℂ] SchwartzBruhat X.G
  levi : H.O.compact.Q →ₗ[ℂ] X.O.compact.Q
  pull : H.C.ac →ₗ[ℂ] X.C.ac
  res : H.O.almost.Q →ₗ[ℂ] X.O.almost.Q
  embed : X.Λ ↪ H.Λ
  compact : ∀ f, pull (H.C.includeTest f) = X.C.includeTest (test f)
  slice : ∀ x f, X.C.slice (X.p x) (pull f) = test (H.C.slice (H.p (embed x)) f)
  component : ∀ x q, X.O.component x (res q) = levi (H.O.component (embed x) q)
  axes : TwistAxes H.Λ
  modelMeasure : axes.dt = H.σ
  quotient : axes.Q ≃ᵐ RealTorus X.Λ
  sourceMeasure : MeasurePreserving quotient axes.dq X.σ
  twists : X.I → axes.Character → H.I
  weighted : ∀ i x f, axes.Matches (X := X) (H := H) quotient x (embed x)
    (fun t => X.S.weighted i t (test f)) (fun κ t => H.S.weighted (twists i κ) t f)
  trace : ∀ i x q, axes.Matches (X := X) (H := H) quotient x (embed x)
    (fun t => X.S.trace i t (levi q)) (fun κ t => H.S.trace (twists i κ) t q)

/-- MW III.2.6(1), (2) on almost compact inputs, followed by the
commutative square and its specialization to compact tests. -/
def PhiRestrictionStatement : Prop :=
  ∀ (X H : PhiCoordinates) (R : PhiRestriction X H),
    FullLattice X.Λ → X.S.TraceSeparates →
    (∀ f i x, X.S.almostWeightedCoefficient X.σ X.C X.p i x (R.pull f) =
      R.axes.average fun κ => H.S.almostWeightedCoefficient H.σ H.C H.p (R.twists i κ) (R.embed x) f) ∧
    (∀ q i x, X.S.almostTraceCoefficient X.σ i x (R.res q) =
      R.axes.average fun κ => H.S.almostTraceCoefficient H.σ (R.twists i κ) (R.embed x) q) ∧
    (∀ f, X.φ (R.pull f) = R.res (H.φ f)) ∧
    ∀ f, X.φ (X.C.includeTest (R.test f)) = R.res (H.φ (H.C.includeTest f))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.PhiRestrictionStatement
