import Langlands.Stabilization.Local.TwistedCuspidal
import Langlands.Stabilization.Local.ConditionalComparison

/-! # Conditional comparison for the measured compact theta maps -/

noncomputable section
open Classical MeasureTheory CategoryTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis Spectral Chamber Schwartz GMFamily EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
  {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
  {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
  {A : StableCoordinates M}

namespace MeasuredPair
variable (R : MeasuredPair.{v,w} C A P O)

def theta : X.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q :=
  R.bottom.symm.toLinearMap.comp ((S.compactTheta (O.φ ⊥) ⊤).comp R.top.toLinearMap)

def thetaE : X.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q :=
  R.bottom.symm.toLinearMap.comp (R.link.θ ⊥)

/-- The additional endpoint identities for the entire regular distribution space. -/
def OnRegular : Prop :=
  ∀ I, O.IsInvariant P I → ∀ d : sourceGeom M, d.val ∈ regularGeom L →
    (∀ l, l ≠ ⊤ → R.link.IE l d.val = I l d) ∧
    ∀ f, I ⊤ d ((sourceChart (G ⊤)).ofCompact (R.top f)) = C.invariant.integral d.val f ∧
      R.link.IE ⊤ d.val ((sourceChart (G ⊤)).ofCompact (R.top f)) =
        C.E.integral C.stable d.val f

/-- One proper constant term tested by a lower form. The two descent expansions
share their Levi coefficients, and their lower terms agree where these contribute. -/
structure ThetaDescent (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  Y : SourceSpace F
  W : SourceLevi M Y
  proper : ¬ IsIso (W.L.levi ≫ W.L.incl)
  c : M.tests.Q →ₗ[ℂ] Y.tests.Q
  normalized : NormalizedTerm W c
  τ : Dist Y.tests
  ct : Dist (sourceChart M).almost
  restrict : ∀ x, ct ((sourceChart M).ofCompact x) = τ (c x)
  aG : Submodule ℝ E
  aM : Submodule ℝ E
  aY : Submodule ℝ E
  K : Type
  [finite : Fintype K]
  aL : K → Submodule ℝ E
  left : K → Dist X.tests
  right : K → Dist X.tests
  ordinary : ∀ f, ct (R.theta f) =
    ∑ l, (descentD aG aY aM (aL l) : ℂ) * left l f
  endoscopic : ∀ f, ct (R.thetaE f) =
    ∑ l, (descentD aG aY aM (aL l) : ℂ) * right l f
  lower : ∀ l, descentD aG aY aM (aL l) ≠ 0 → left l = right l

attribute [instance] ThetaDescent.finite

def Captures (f : X.tests.Q) (s : Finset (HeightImage M.α)) : Prop :=
  ∀ p, (sourceChart M).ht p ∉ s → (sourceChart M).almost.eval p (R.difference f) = 0

/-- A finite Laurent polynomial, with the positive Fourier phase. -/
def polynomial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Submodule ℝ E} {Λ : AddSubgroup a} (e : HeightImage M.α ≃+ Λ)
    (χ : Dist M.tests) (f : X.tests.Q) (s : Finset (HeightImage M.α)) : Torus Λ → ℂ :=
  ∑ y ∈ s, χ ((sourceChart M).component y (R.difference f)) • monomial (e y)

end MeasuredPair

def TwistedConditionalStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
    {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
    {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
    {A : StableCoordinates M} (R : MeasuredPair.{v,w} C A P O),
    EndoscopicWeightedIdentityRegular C →
    (∀ f, ∃ s, R.Captures f s ∧
      R.difference f = (sourceChart M).ofCompact
        (∑ y ∈ s, (sourceChart M).component y (R.difference f))) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {Φ : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a},
      (∀ r ∈ Φ, -r ∈ Φ) → FullLattice Λ →
    ∀ (e : HeightImage M.α ≃+ Λ)
      (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      (ω : parabolics Φ a → a → ℝ), IsPartition ω →
    ∀ {J Rep : Type} (B : J → R.ThetaDescent E) (χ : Rep → Dist M.tests),
      (∀ ρ f s, R.Captures f s → LinkPair.TraceDifference σ ω (R.polynomial e (χ ρ) f s)) →
      (∀ x, (∀ j, (B j).τ ((B j).c x) = 0) → (∀ ρ, χ ρ x = 0) → x = 0) →
      R.thetaE = R.theta ∧
      (∀ p hp, R.correction p hp = 0) ∧
      (R.OnRegular → ∀ d : sourceGeom M, d.val ∈ regularGeom L →
        R.link.compact d.val = (P.compact S ⊤ d).comp R.top.toLinearMap)

end Langlands.Stabilization.Local.Twisted
