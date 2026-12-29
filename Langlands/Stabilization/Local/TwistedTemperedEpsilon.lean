import Langlands.Stabilization.Local.TwistedTemperedTheta
import Langlands.Stabilization.Local.TwistedHaarSchwartz

/-! # Tempered spectra of the measured cuspidal defect -/

noncomputable section
open MeasureTheory
open scoped TensorProduct
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis HarishChandraSchwartz Spectral Schwartz EndoscopicSpectrum
open WeightedPadic GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}

/-- Transport of compact classes along an identification of source spaces. -/
def transportTestClass {Y : SourceSpace F} (h : M = Y) : M.tests.Q →ₗ[ℂ] Y.tests.Q := by
  subst Y
  exact LinearMap.id

/-- Compact orbital classes supported on the cuspidal part in the regular orbital sense. -/
def cuspCompact (M : SourceSpace F) : Submodule ℂ M.tests.Q :=
  (cuspAlmost M).comap (sourceChart M).ofCompact

/-- For each tempered trace a finite family of elliptically expanded tempered
forms detects it on compact cuspidal classes. The family may depend on the trace. -/
def EllipticDetection [CharZero F] (E : LeviTransfers L)
    {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    (e : HeightImage M.α ≃+ Λ) {κ : Type} (r : κ → V) (q : (sourceChart M).almost.Q) : Prop :=
  ∀ χ ∈ temperedTraces M, ∃ (n : ℕ) (ρ : Fin n → Dist M.tests),
    (∀ i, ρ i ∈ Submodule.span ℂ (temperedTraces M) ∧
      Nonempty (EllipticExpansion E e r q (ρ i))) ∧
    ∀ x ∈ cuspCompact M, (∀ i, ρ i x = 0) → χ x = 0

def TwistedTemperedEpsilonStatement : Prop :=
  TemperedTraceStatement.{0,0} → SpectrumComparisonStatement.{0} → SpectralSupportLaws →
  IntegratedPolynomialStatement.{0,0,0,0,0,0} → WeightedCharacterStatement.{0,0,0,0,0,0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
    {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
    {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
    {A : StableCoordinates M} (R : MeasuredPair.{v,w} C A P O)
    (B : StableCoordinates X) (I : ComparisonDomain) (J : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion I) t L →
    LocalInductionHypotheses (GermPairAssertion J) t L →
    (∀ dim : TwistedDimensionStatement.{0}, Expansions dim C I J A B) →
    DescentCoverage C I →
    let T := tests t B.param.P.value
    let Q := T ⊗[ℂ] HaarLine.Mes (rationalPoints X.G)
    ∃ (E : Q →ₗ[ℂ] (cuspAlmost M) ⊗[ℂ] HaarLine.Mes (rationalPoints M.G))
      (u : Q →ₗ[ℂ] (twistedHeight M.α).ac ⊗[ℂ] HaarLine.Mes (rationalPoints M.G)),
      (∀ Z, A.coord.param.IsEvaluation Z →
        ∀ (dm : Measure (rationalPoints M.G)) [dm.IsHaarMeasure], HaarIdentity C B Z dm E) ∧
      (∀ f (dm : Measure (rationalPoints M.G)) [dm.IsHaarMeasure],
        let g := HaarLine.testCoord dm (twistedHeight M.α).ac (u f)
        (sourceChart M).almost.classOf g = (HaarLine.testCoord dm (cuspAlmost M) (E f)).val ∧
        ∃ K : CompactOpenSubgroup (rationalPoints M.G), IsBiInvariant K.toSubgroup g.val) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V},
        FullLattice Λ → ∀ e : HeightImage M.α ≃+ Λ,
        ∃ p : V →ₗ[ℝ] (FixedCharacter M.α → ℝ), (∀ x, p (e x) = x.val) ∧
        ∀ (Y : TemperedTower H),
          (∀ l g h, ∃ Φ, IsRationalPhi (Y.inc l g h) (Y.frame l).e (Y.frame l).σ (Y.J l g h) Φ ∧
            Φ.comp (twistedHeight (G g).α).includeTest = O.φ l g) →
        ∀ (a : HeightImage (G ⊥).α ≃+ Λ) {κ : Type} (r : κ → V) (b : M = G ⊥),
          (∀ y q, transportTestClass b ((sourceChart M).component (e.symm y) (R.bottom.symm q)) =
            (sourceChart (G ⊥)).component (a.symm y) q) →
          Y.Blocks ⊥ a r →
          ∀ f (dm : Measure (rationalPoints M.G)) [dm.IsHaarMeasure],
          let x := (HaarLine.ratio dm M.D.dg)⁻¹ • HaarLine.testCoord X.D.dg T f
          let g := HaarLine.testCoord dm (twistedHeight M.α).ac (u f)
          EllipticDetection C.E e r (R.endoscopicClass x.val) →
          let π : Set ((sourceChart M).compact.Q →ₗ[ℂ] ℂ) := temperedTraces M
          HasSpectrum (sourceChart M) (p ∘ r) (Submodule.span ℂ π)
              (HaarLine.testCoord dm (cuspAlmost M) (E f)).val ∧
            EpsilonSchwartz.IsSchwartzRepresentative (p ∘ r) (sourceChart M)
              (Submodule.span ℂ π) L.L.regular
              (fun i => C.E.integral C.stable (M.tests.eval i) x.val -
                C.invariant.integral (M.tests.eval i) x.val) g

end Langlands.Stabilization.Local.Twisted
