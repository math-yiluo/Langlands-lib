import Langlands.Stabilization.Local.TwistedMeasuredDefect
import Langlands.Stabilization.Local.TwistedSchwartz

/-! # Finite change in the spectrum of the measured theta difference -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Langlands.Stabilization.Local.Weighted EndoscopicSpectrum
open HarmonicAnalysis HarishChandraSchwartz Spectral Schwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe v w z

/-- The exceptional heights are independent of the linear functional
testing the spectrum. The Fourier correction is regular without denominators. -/
def FiniteCorrection {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {H : HeightChart G Λ} {Idx : Type} (O : OrbitalChart H Idx) (x y : O.almost.Q) : Prop :=
  (∃ Z : Set Λ, Z.Finite ∧ ∀ a ∉ Z, O.component a x = O.component a y) ∧
  (∀ χ : O.compact.Q →ₗ[ℂ] ℂ, RapidlyDecreasing (classCoefficient O χ y) →
    ∃ g ∈ regular Λ, classSpectralFunction O χ x =
      classSpectralFunction O χ y + imaginaryRestriction g) ∧
  ∀ {κ : Type z} (coroot : κ → V) (π : Set (O.compact.Q →ₗ[ℂ] ℂ)),
    HasSpectrum O coroot π x ↔ HasSpectrum O coroot π y

def MeasuredSpectrum {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (B : StableCoordinates X) (θ : X.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q)
    (u : tests t B.param.P.value →ₗ[ℂ] (twistedHeight M.α).ac) : Prop :=
  ∀ {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ X.G}
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {Rr : RootRealization i R}
    (V : LeviTorus Rr (L.L.levi ≫ L.L.incl) (adjointAt X.α L.L.z).hom
      (rationalPoints.mapEquiv M.α)),
    let H := projectedHeight M.G V.project
    ∃ e : HeightImage M.α ≃+ H.range,
      (∀ x : rationalPoints M.G,
        e ((twistedHeight M.α).height x) = H.rangeRestrict (Additive.ofMul x)) ∧
      Nonempty (HeightChange (chart M) e) ∧
      ∀ T : HeightChange (chart M) e,
      let O := ((chart M).reindex e).orb
      ∀ f : tests t B.param.P.value,
      FiniteCorrection O (T.classes (epsilon C B.coord f)) (T.classes (θ f.val)) ∧
      ∀ {κ : Type z} (coroot : κ → Rr.subtorusSpace V.f)
        (π : Set (O.compact.Q →ₗ[ℂ] ℂ)),
        HasSpectrum O coroot π (T.classes (θ f.val)) →
          EpsilonSchwartz.IsSchwartzRepresentative coroot O (Submodule.span ℂ π) L.L.regular
            (fun i => C.E.integral C.stable (M.tests.eval i) f.val -
              C.invariant.integral (M.tests.eval i) f.val) (T.test (u f))

def TwistedMeasuredSpectrumStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
    {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
    {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
    {A : StableCoordinates M} (R : MeasuredPair.{v,w} C A P O),
    ∀ (B : StableCoordinates X) (I : ComparisonDomain) (J : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion I) t L →
    LocalInductionHypotheses (GermPairAssertion J) t L →
    (∀ dim : TwistedDimensionStatement.{0}, Expansions dim C I J A B) →
    ∃ u : tests t B.param.P.value →ₗ[ℂ] (twistedHeight M.α).ac,
      (∀ f, (sourceChart M).almost.classOf (u f) = epsilon C B.coord f ∧
        ∃ K : CompactOpenSubgroup (rationalPoints M.G), IsBiInvariant K.toSubgroup (u f).val) ∧
      MeasuredSpectrum.{z} C B R.difference u

end Langlands.Stabilization.Local.Twisted
