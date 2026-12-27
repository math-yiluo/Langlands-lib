import Langlands.Stabilization.Local.TwistedHaarEpsilon
import Langlands.Stabilization.Local.TwistedEllipticQuotient

/-! # Schwartz representatives of the measured map in the original height space -/

noncomputable section
open MeasureTheory
open scoped TensorProduct
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis HarishChandraSchwartz Spectral Schwartz EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w

/-- A single measured epsilon map and a linear lift to almost compact functions.
The coroot rays are transported to the space of values of the twisted logarithm. -/
def TwistedHaarSchwartzStatement : Prop :=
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
        ∀ (Y : CharacterTower H), Y.Represents O →
        ∀ (a : HeightImage (G ⊥).α ≃+ Λ) {κ : Type} (r : κ → V)
          (k : M.tests.Q →ₗ[ℂ] (G ⊥).tests.Q),
          (∀ y q, k ((sourceChart M).component (e.symm y) (R.bottom.symm q)) =
            (sourceChart (G ⊥)).component (a.symm y) q) →
          Y.Rational ⊥ a r →
          ∀ f (dm : Measure (rationalPoints M.G)) [dm.IsHaarMeasure],
          let x := (HaarLine.ratio dm M.D.dg)⁻¹ • HaarLine.testCoord X.D.dg T f
          let g := HaarLine.testCoord dm (twistedHeight M.α).ac (u f)
          let ordinary := Submodule.span ℂ (Set.range fun i => (Y.trace ⊥ i).comp k)
          let elliptic := Submodule.span ℂ {χ : Dist M.tests |
            Nonempty (EllipticExpansion C.E e r (R.endoscopicClass x.val) χ)}
          ∀ π : Submodule ℂ (Dist M.tests), π ≤ (ordinary ⊓ elliptic) ⊔ inducedForms C I →
            HasSpectrum (sourceChart M) (p ∘ r) (π : Set (Dist M.tests))
              (HaarLine.testCoord dm (cuspAlmost M) (E f)).val ∧
            EpsilonSchwartz.IsSchwartzRepresentative (p ∘ r) (sourceChart M)
              (π : Set (Dist M.tests)) L.L.regular
              (fun i => C.E.integral C.stable (M.tests.eval i) x.val -
                C.invariant.integral (M.tests.eval i) x.val) g

end Langlands.Stabilization.Local.Twisted
