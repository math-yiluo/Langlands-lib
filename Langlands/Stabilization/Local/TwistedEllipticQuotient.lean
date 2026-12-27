import Langlands.Stabilization.Local.TwistedCuspidal
import Langlands.Stabilization.Local.TwistedEpsilonTraces

/-! # The height coefficients of epsilon modulo proper induction -/

noncomputable section
open CategoryTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis HarishChandraSchwartz Spectral Schwartz EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- Induced forms for proper Levi embeddings carrying the indicated descent formulas.
The inducing functional is arbitrary on the lower compact orbital quotient. -/
def inducedForms (C : ComparisonInputs t L) (I : ComparisonDomain) :
    Submodule ℂ (Dist M.tests) :=
  Submodule.span ℂ {χ | ∃ (R : SourceSpace F) (U : SourceLevi M R)
    (K : SourceLevi X R) (E : LeviTransfers K)
    (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (Λ : Type) (_ : Fintype Λ) (T : InducedRows C I U K E V Λ) (τ : Dist R.tests),
    (¬ IsIso (U.L.levi ≫ U.L.incl)) ∧ T.c.dualMap τ = χ}

def TwistedEllipticQuotientStatement : Prop :=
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
    let Z := inducedForms C I
    (∃! Q : (Dist M.tests ⧸ Z) →ₗ[ℂ] tests t B.param.P.value →ₗ[ℂ] (HeightImage M.α → ℂ),
      ∀ χ f a, Q (Z.mkQ χ) f a = χ ((sourceChart M).component a (epsilon C B.coord f))) ∧
    ∃ u : tests t B.param.P.value →ₗ[ℂ] (twistedHeight M.α).ac,
      ∀ f, (sourceChart M).almost.classOf (u f) = epsilon C B.coord f ∧
        (∃ K : CompactOpenSubgroup (rationalPoints M.G), IsBiInvariant K.toSubgroup (u f).val) ∧
      ∀ (Y : CharacterTower H), Y.Represents O →
      ∀ {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V},
        FullLattice Λ → ∀ (e : HeightImage M.α ≃+ Λ) (a : HeightImage (G ⊥).α ≃+ Λ)
          (T : HeightChange (chart M) e) {κ : Type z} (r : κ → V)
          (k : M.tests.Q →ₗ[ℂ] (G ⊥).tests.Q),
          (∀ y q, k ((sourceChart M).component (e.symm y) (R.bottom.symm q)) =
            (sourceChart (G ⊥)).component (a.symm y) q) →
          Y.Rational ⊥ a r →
          let ordinary := Submodule.span ℂ (Set.range fun i => (Y.trace ⊥ i).comp k)
          let elliptic := Submodule.span ℂ {χ : Dist M.tests |
            Nonempty (EllipticExpansion C.E e r (R.endoscopicClass f.val) χ)}
          let W := ((chart M).reindex e).orb
          ∀ π : Submodule ℂ (Dist M.tests), π ≤ (ordinary ⊓ elliptic) ⊔ Z →
            HasSpectrum W r (π : Set (Dist M.tests)) (T.classes (epsilon C B.coord f)) ∧
            EpsilonSchwartz.IsSchwartzRepresentative r W (π : Set (Dist M.tests)) L.L.regular
              (fun p => C.E.integral C.stable (M.tests.eval p) f.val -
                C.invariant.integral (M.tests.eval p) f.val) (T.test (u f))

end Langlands.Stabilization.Local.Twisted
