import Langlands.Stabilization.Local.TwistedTemperedTower
import Langlands.Stabilization.Local.TwistedBlockSpectrum

/-! # Compact theta on the span of all tempered traces -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open Endoscopy.Weighted.OrbitalGerm (Dist)
open HarmonicAnalysis Spectral Weighted WeightedPadic Schwartz EndoscopicSpectrum GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
  {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}

/-- The compact orbital traces of all small tempered presentations. -/
def temperedTraces (M : SourceSpace F) : Set (Dist M.tests) :=
  {χ | ∃ τ : TemperedOmega.{0} M, ∀ f, χ (M.tests.classOf f) = τ.trace f}

namespace TemperedTower
variable (B : TemperedTower H)

/-- Conjugation on rational coefficients, including the diagonal
unweighted term on the compact height slice. -/
def Conjugates : Prop :=
  (∀ g a f, (G g).tests.classOf (H.δ g a f) = 0) ∧
  ∀ l g (h : l < g) a f (τ : TemperedOmega.{0} (G l)) y,
    rationalCoefficient (B.frame l).e (B.frame l).σ (B.J l g h) τ y (H.δ g a f) =
      τ.trace ((twistedHeight (G l).α).compactCut (HeightChart.point y) (H.q g a l f)) +
        ∑ k ∈ Finset.univ.filter (· < g),
          if hk : l < k then
            rationalCoefficient (B.frame l).e (B.frame l).σ (B.J l k hk) τ y (H.q g a k f)
          else 0

/-- Finite block expansions of the actual weighted families after
transport to the chosen height lattice of the lower group. -/
def Blocks (l : N) {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    (e : HeightImage (G l).α ≃+ Λ) {κ : Type z} (r : κ → V) : Prop :=
  ∀ g (h : l < g) (τ : TemperedOmega.{0} (G l))
    (d : RealTorus Λ →+ RealTorus (Weighted.heightLattice (B.frame l).n)),
    DualProjection ((B.frame l).e.symm.trans e).toAddMonoidHom d →
    (fun s => B.J l g h τ (d s)) ∈ Submodule.span ℂ (blockCharacters (G g) Λ r)

end TemperedTower

def TwistedTemperedThetaStatement : Prop :=
  TemperedTraceStatement.{0,0} → SpectrumComparisonStatement.{0} →
  SpectralSupportLaws → SpectralPhiLaws →
  HeightSupportStatement.{0,0,0,0,0,0} → PaleyWienerRealizationStatement.{0,0,0,0,0,0,0,0} →
  WeightedCharacterPhiStatement.{0,0,0,0,0,0} → HeightCoordinatesStatement.{0,0,0,0,0,0} →
  IntegratedPolynomialStatement.{0,z,0,0,0,0} → WeightedCharacterStatement.{0,z,0,0,0,0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
    {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}
    (B : TemperedTower H), B.Conjugates →
    ∃ (A : CharacterTower H) (O : OrdinaryMaps H),
      B.Covers A ∧ A.Represents O ∧
      (∀ l, Set.range (A.trace l) = temperedTraces (G l)) ∧
      (∀ l g h, ∃ hΦ : ∃! Φ, IsRationalPhi (B.inc l g h) (B.frame l).e (B.frame l).σ
        (B.J l g h) Φ,
        O.φ l g = rationalPhiCompact (B.inc l g h) (B.frame l).e (B.frame l).σ (B.J l g h) hΦ) ∧
      ∀ (l : N) {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V},
        FullLattice Λ → ∀ (e : HeightImage (G l).α ≃+ Λ) (T : HeightChange (chart (G l)) e)
          {κ : Type z} (r : κ → V), B.Blocks l e r →
          A.Rational l e r ∧
          let W := ((chart (G l)).reindex e).orb
          let π : Set (W.compact.Q →ₗ[ℂ] ℂ) := temperedTraces (G l)
          (∀ g f, HasSpectrum W r (Submodule.span ℂ π) (T.classes (O.φ l g f))) ∧
          ∀ g x, HasSpectrum W r (Submodule.span ℂ π)
            (T.classes (S.compactTheta (O.φ l) g x))

end Langlands.Stabilization.Local.Twisted
