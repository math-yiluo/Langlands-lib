import Langlands.Stabilization.Local.PeakOrbit
import Langlands.Stabilization.Local.EndoscopicFrequency

/-! # The peak limit in the comparison of X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj FourierTransform Topology
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.PeakPassage

open LeviPeak PeakOrbit EndoscopicFrequency
universe v w v' w' u

/-- The multiplier acts at the ambient infinitesimal character, independently
of the modulation applied to the initial test. -/
def Iterates {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) {P : AdelicDiscreteModel D}
    (g : P.A → D.Test) (m : CanonicalInfinitesimalCharacter F G D.smooth → ℂ)
    (a : ℕ → P.A → D.Test) : Prop :=
  a 0 = g ∧ ∀ n p i, (S.rep i).integrated (a (n+1) p) =
    m (S.infinitesimal i) • (S.rep i).integrated (a n p)

/-- Choose a single multiplier, take the two limits in X.7.2, and
recover vanishing for the specified character from the comparison at
all central translates. -/
def Statement : Prop :=
  PeakOrbit.Statement.{v,w,v',w',u} → EndoscopicFrequency.Statement.{v,w,v',w',u} →
  HeightModulation.Statement.{v,w} → CompactSpectrum.Statement → AmbientFourier.Statement.{v,w} →
  AdelicDiscreteDecompositionStatement.{v,w,v',w',u} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (P : AdelicDiscreteModel D) (N : AdelicSpectralNorms D) (d : I → ℂ),
    P.Realizes K S N d → B.Inputs N →
    ∀ (_ : CountedDiscreteSpectrum P.induction.hsmooth
      (canonicalL2RightAction F G centralSplitTorusCharacter P.induction.hG))
      (_ : ∀ l, CountedDiscreteSpectrum P.induction.hsmooth (P.family.source P.inputs l).ρ)
      (V : Finset (FinitePlace F)) (U : Set D.Test) (g : P.A → D.Test) (k : P.A → B.Matches V),
    ram ⊆ V → S.AdmitsPeaks N U → (∀ p, g p ∈ U) → Twists P g → IsUnitOff K.L V (g 0).val →
    (∀ p j, (B.source j.val).tests.IsMatch V (g p) (k p j)) →
    (∀ j : ↥(B.E V), Regular (B.source j.val).spectrum (B.source j.val).stable (fun p => k p j)) →
    ∀ (_ : ProperLeviMap D E) (L : AdelicDiscreteModel E) (J : AdelicLevels F M)
      (h : P.A → Cut L) (s : Set (Labels E J V))
      (ξ : Labels E J V → L.A → CanonicalInfinitesimalCharacter F G D.smooth),
    (∀ X, Absolute (h X) J V) → (∀ X j p, frequency (h X) j p ≠ 0 → j ∈ s) →
    (∀ j ∈ s, ImaginaryShift N (ξ j)) → (∀ j ∈ s, ∀ p, D.IsHermitian (ξ j p)) →
    (∃ R : ℝ, ∀ j ∈ s, N.realSize (ξ j 0) ≤ R) →
    ∀ ν : CanonicalInfinitesimalCharacter F G D.smooth, D.IsHermitian ν →
    ∃ m, S.AdmitsMultiplier U m ∧ m ν = 1 ∧
      (∃ a, Iterates S (P := P) g m a ∧ ∀ n p, a n p ∈ U) ∧
      (∀ j ∈ s, ∀ᵐ p : L.A, Tendsto (fun n : ℕ => m (ξ j p) ^ n) atTop (𝓝 0)) ∧
      ∀ a, Iterates S (P := P) g m a →
        let Δ := fun n p => S.trace d (a n p) - B.distribution (a n p)
        let δ := fun p => S.traceAt d ν (g p) - S.traceAt B.coefficients ν (g p)
        let t := fun X (n : ℕ) j (p : L.A) => m (ξ j p) ^ n * frequency (h X) j p
        (∀ n, Continuous (Δ n) ∧ Integrable (Δ n)) ∧
        (∀ p, Tendsto (fun n => Δ n p) atTop (𝓝 (δ p))) ∧
        ∀ _ : (∀ X n j, AEStronglyMeasurable (t X n j) volume),
        (∀ X, (∀ n, (∀ j, Integrable (t X n j)) ∧
          Summable (fun j => ∫ p, ‖t X n j p‖)) ∧
          Tendsto (fun n => ∑' j, ∫ p, t X n j p) atTop (𝓝 0)) ∧
        ∀ x : ℂ, (∀ X n, 𝓕⁻ (Δ n) X = x * ∑' j, ∫ p, t X n j p) →
          (∀ p, S.traceAt d ν (g p) = S.traceAt B.coefficients ν (g p)) ∧
          S.traceAt d ν (g 0) = S.traceAt B.coefficients ν (g 0)

end Langlands.Stabilization.Local.PeakPassage
