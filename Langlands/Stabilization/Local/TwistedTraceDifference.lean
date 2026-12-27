import Langlands.Stabilization.Local.TwistedRegularTransfer

/-! # Comparing the compact maps from their two imaginary traces -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis Spectral Chamber Schwartz GMFamily EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w

/-- A trace on one almost compact class, including its own chamber vanishing.
Only the imaginary values of the continuation are specified by the series. -/
def VanishingTrace {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : SourceSpace F}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}
    (e : HeightImage M.α ≃+ Λ) (σ : Measure (RealTorus Λ))
    (ω : parabolics Φ a → a → ℝ) (χ : Dist M.tests) (q : (sourceChart M).almost.Q) : Prop :=
  let c := fun y : Λ => χ ((sourceChart M).component (e.symm y) q)
  RapidlyDecreasing c ∧ ∃ Z, Vanishes σ ω Z ∧ series c = imaginaryRestriction Z

def TwistedTraceDifferenceStatement : Prop :=
  OrbitTransportLaws.{v} → OrbitCharacterLaws.{v} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
    {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
    {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
    {A : StableCoordinates M} (R : MeasuredPair.{v,w} C A P O)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a},
    (∀ r ∈ Φ, -r ∈ Φ) → FullLattice Λ →
    ∀ (e : HeightImage M.α ≃+ Λ) (σ : Measure (RealTorus Λ))
      [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      (ω : parabolics Φ a → a → ℝ), IsPartition ω →
    ∀ {J Rep : Type} (B : J → R.ThetaDescent E) (χ : Rep → Dist M.tests),
      (∀ ρ f, VanishingTrace (M := M) e σ ω (χ ρ) (R.theta f)) →
      (∀ ρ f, VanishingTrace (M := M) e σ ω (χ ρ) (R.thetaE f)) →
      (∀ x, (∀ j, (B j).τ ((B j).c x) = 0) → (∀ ρ, χ ρ x = 0) → x = 0) →
      (∀ ρ f s, R.Captures f s →
        LinkPair.TraceDifference σ ω (R.polynomial e (χ ρ) f s)) ∧
      (EndoscopicWeightedIdentityRegular C →
        R.thetaE = R.theta ∧
        ∃ K : C.E.rows, R.family.Evaluates K ∧ ∀ d : sourceGeom M, d.val ∈ regularGeom L →
          (∃ b, R.labels.Carries R.locus b ∧ C.E.transfer b = d.val) ∧
          ∀ b : C.E.inputs, R.labels.Carries R.locus b → C.E.transfer b = d.val →
            C.E.weighted K b = (P.compact S ⊤ d).comp R.top.toLinearMap)

end Langlands.Stabilization.Local.Twisted
