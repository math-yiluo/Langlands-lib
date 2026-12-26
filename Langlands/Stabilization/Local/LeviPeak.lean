import Langlands.Stabilization.Spectral.AdelicDiscreteDecomposition
import Langlands.Stabilization.Spectral.AdelicDiscreteModel
import Langlands.Stabilization.Spectral.AdelicProperLevi
import Langlands.Stabilization.Spectral.AdelicMultiplierSeparation
import Mathlib.Analysis.Fourier.Inversion

/-! # The proper Levi contribution to peak multiplier limits in X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical FourierTransform Topology RealInnerProductSpace
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.LeviPeak

universe v w v' w' u
variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {L : AdelicDiscreteModel E}

/-- A test compact after cutoff at every height, with a compact
representative at each height where its coefficient is evaluated. -/
structure Cut (L : AdelicDiscreteModel E) where
  h : AdelicGroupPoints F M → ℂ
  b : L.A → L.A → ℂ
  continuous : ∀ X, Continuous (b X)
  compact : ∀ X, HasCompactSupport (b X)
  one : ∀ X, b X X = 1
  test : L.A → E.Test
  eq : ∀ X g, (test X).val g = b X (L.B.height g) * h g

abbrev Labels (E : AdelicTwist F M) (K : AdelicLevels F M) (V : Finset (FinitePlace F)) :=
  CanonicalInfinitesimalCharacter F M E.smooth × K.Character V

variable {K : AdelicLevels F M} {V : Finset (FinitePlace F)}

/-- Use the normalized operators and external Fourier phase of X.5.1. -/
def height (h : Cut L) (j : Labels E K V) (X : L.A) : ℂ :=
  L.atHeight K V j.1 j.2 (h.test X) X

def frequency (h : Cut L) (j : Labels E K V) : L.A → ℂ := 𝓕 (height h j)

def Absolute (h : Cut L) (K : AdelicLevels F M) (V : Finset (FinitePlace F)) : Prop :=
  (∀ j : Labels E K V, Integrable (frequency h j)) ∧
  Summable (fun j : Labels E K V => ∫ p, ‖frequency h j p‖)

/-- The multiplier law of X.7.1 on the imaginary axis and the
exceptional frequencies for a proper Levi. -/
def Shift (_R : ProperLeviMap D E) (h : ℕ → Cut L)
    (m : CanonicalInfinitesimalCharacter F G D.smooth → ℂ)
    (ξ : Labels E K V → L.A → CanonicalInfinitesimalCharacter F G D.smooth) : Prop :=
  ∀ j : Labels E K V,
    (∀ n, Integrable (height (h n) j) ∧ ContinuousAt (height (h n) j) 0 ∧
      ∀ p, frequency (h (n+1)) j p = m (ξ j p) * frequency (h n) j p) ∧
    (∀ p, frequency (h 0) j p ≠ 0 → ‖m (ξ j p)‖ ≤ 1) ∧
    ∃ l : L.A →ₗ[ℝ] ℝ, l ≠ 0 ∧
      (l '' {p | frequency (h 0) j p ≠ 0 ∧ ‖m (ξ j p)‖ = 1}).Countable

/-- Evaluate ambient discrete traces on the test twisted by the
frequency `p`. The central determinant is already in the discrete model. -/
def Twists (P : AdelicDiscreteModel D) (g : P.A → D.Test) : Prop :=
  ∀ p a, (g p).val a = (𝐞 (-⟪P.B.height a, p⟫) : ℂ) * (g 0).val a

/-- With the comparison at all ambient heights and the X.7.3 bound,
the Levi sums tend to zero. Fourier inversion after the ambient
limit gives equality for the specified infinitesimal character. -/
def Statement : Prop :=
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
    ∀ (R : ProperLeviMap D E) (L : AdelicDiscreteModel E) (J : AdelicLevels F M)
      (V : Finset (FinitePlace F)) (h : P.A → ℕ → Cut L) (g : ℕ → P.A → D.Test)
      (ν : CanonicalInfinitesimalCharacter F G D.smooth)
      (m : CanonicalInfinitesimalCharacter F G D.smooth → ℂ)
      (ξ : Labels E J V → L.A → CanonicalInfinitesimalCharacter F G D.smooth) (x : ℂ),
    (∀ X, Absolute (h X 0) J V ∧ Shift R (h X) m ξ) →
    (∀ n, Twists P (g n)) →
    (∀ n p i, (S.rep i).integrated (g (n+1) p) =
      m (S.infinitesimal i) • (S.rep i).integrated (g n p)) →
    (∀ p, ∃ T : TestTypes (K.full D), T.Contains (K.full D).subtype (g 0 p).val) →
    m ν = 1 → (∀ p χ, S.traceAt d χ (g 0 p) ≠ 0 ∨ S.traceAt B.coefficients χ (g 0 p) ≠ 0 →
      χ ≠ ν → ‖m χ‖ < 1) →
    Integrable (fun p => (∑' χ, ‖S.traceAt d χ (g 0 p)‖) +
      ∑' χ, ‖S.traceAt B.coefficients χ (g 0 p)‖) →
    (∀ n, AEStronglyMeasurable (fun p => S.trace d (g n p) - B.distribution (g n p)) volume) →
    Continuous (fun p => S.traceAt d ν (g 0 p) - S.traceAt B.coefficients ν (g 0 p)) →
    (∀ X n, 𝓕⁻ (fun p => S.trace d (g n p) - B.distribution (g n p)) X =
      x * ∑' j : Labels E J V, height (h X n) j 0) →
    (∀ X, (∀ n, Absolute (h X n) J V ∧ Summable (fun j : Labels E J V => height (h X n) j 0)) ∧
      Tendsto (fun n => ∑' j : Labels E J V, height (h X n) j 0) atTop (𝓝 0)) ∧
    (∀ p, S.traceAt d ν (g 0 p) = S.traceAt B.coefficients ν (g 0 p)) ∧
    S.traceAt d ν (g 0 0) = S.traceAt B.coefficients ν (g 0 0)

end Langlands.Stabilization.Local.LeviPeak
