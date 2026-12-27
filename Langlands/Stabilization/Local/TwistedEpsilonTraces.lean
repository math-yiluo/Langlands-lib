import Langlands.Stabilization.Local.TwistedMeasuredDefect
import Langlands.Stabilization.Local.TwistedThetaSpectrum
import Langlands.Stabilization.Local.TwistedTransferSpectrum
import Langlands.Stabilization.Local.TwistedSchwartz

/-! # The measured local map on ordinary and transferred trace families -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis HarishChandraSchwartz Spectral Schwartz EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w z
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

def endoscopicClass (x : X.tests.Q) : (sourceChart M).almost.Q :=
  R.bottom.symm (R.link.θ ⊥ x)

/-- The bottom identification respects the compact trace of every height slice. -/
def Aligned (Y : CharacterTower H) {V : Type z} [AddCommGroup V] [Module ℝ V]
    {Λ : AddSubgroup V} (e : HeightImage M.α ≃+ Λ) (a : HeightImage (G ⊥).α ≃+ Λ)
    (χ : Y.I ⊥ → Dist M.tests) : Prop :=
  ∀ i y q, χ i ((sourceChart M).component (e.symm y) (R.bottom.symm q)) =
    Y.trace ⊥ i ((sourceChart (G ⊥)).component (a.symm y) q)

end MeasuredPair

def TwistedEpsilonTracesStatement : Prop :=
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
    ∃ u : tests t B.param.P.value →ₗ[ℂ] (twistedHeight M.α).ac,
      ∀ f, (sourceChart M).almost.classOf (u f) = epsilon C B.coord f ∧
        (∃ K : CompactOpenSubgroup (rationalPoints M.G), IsBiInvariant K.toSubgroup (u f).val) ∧
      ∀ (Y : CharacterTower H), Y.Represents O →
      ∀ {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V},
        FullLattice Λ → ∀ (e : HeightImage M.α ≃+ Λ) (a : HeightImage (G ⊥).α ≃+ Λ)
          (T : HeightChange (chart M) e) {κ : Type z} (r : κ → V)
          (χ : Y.I ⊥ → Dist M.tests), R.Aligned Y e a χ → Y.Rational ⊥ a r →
          (∀ i, SpectralExpansion C.E e r (R.endoscopicClass f.val) (χ i)) →
          let W := ((chart M).reindex e).orb
          let π : Set (W.compact.Q →ₗ[ℂ] ℂ) := Set.range χ
          HasSpectrum W r (Submodule.span ℂ π) (T.classes (epsilon C B.coord f)) ∧
          EpsilonSchwartz.IsSchwartzRepresentative r W (Submodule.span ℂ π) L.L.regular
            (fun p => C.E.integral C.stable (M.tests.eval p) f.val -
              C.invariant.integral (M.tests.eval p) f.val) (T.test (u f))

end Langlands.Stabilization.Local.Twisted
