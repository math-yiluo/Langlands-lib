import Langlands.Stabilization.Local.WeightedCharacters.SpectralShift
import Mathlib.Analysis.Calculus.LogDeriv

/-! # Opposite weights in the maximal Levi case -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Global.FunctionalEquationComparison
open Filter _root_.Polynomial
open scoped _root_.Topology ComplexConjugate

universe v

/-- The two scalar spectral coordinates start at `z` and `-z`. With `c = 1`
both receive the increment `s` of X.4.1 (1). With `c = -1` the increments
come from one common shift of the original weight parameter. -/
def pairedVariation (f g : ℂ → ℂ) (c z s : ℂ) : ℂ :=
  (f (z + s) / f (z + s / 2)) * (g (-z + c * s) / g (-z + c * s / 2))

/-- The symmetric logarithmic derivative of X.4.1 (1) in the coordinate `z`. -/
def pairedLogDeriv (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (logDeriv f z + logDeriv g (-z)) / 2

/-- Mœglin–Waldspurger X.4.1, pp. 1178–1179, equation (1) and cancellation
at the imaginary axis. The input of unitarity and duality is expressed on
the unramified Euler polynomials. Regularity means holomorphic extension
of the punctured germ, including at zeros and poles of the individual ratios. -/
def PairedRatioStatement : Prop :=
  ∀ {ι : Type v} (N : ι → ℕ), (∀ i, 1 < N i) →
    ∀ (p q : ι → ℂ[X]) (L M : ℂ → ℂ), HasPartialL N p L → HasPartialL N q M →
    let f := weightRatio L
    let g := weightRatio M
    (∀ c z : ℂ, DifferentiableAt ℂ f z → DifferentiableAt ℂ g (-z) → f z ≠ 0 → g (-z) ≠ 0 →
      HasDerivAt (pairedVariation f g c z) ((logDeriv f z + c * logDeriv g (-z)) / 2) 0) ∧
    ((∀ i, q i = (p i).map (starRingEnd ℂ)) →
      MeromorphicEq g (fun z => conj (f (conj z))) ∧
      ∀ z : ℂ, z.re = 0 → meromorphicOrderAt f z = meromorphicOrderAt g (-z) ∧
        ∃ H : ℂ → ℂ, AnalyticAt ℂ H z ∧ pairedLogDeriv f g =ᶠ[𝓝[≠] z] H ∧
          ∀ᶠ w in 𝓝[≠] z, HasDerivAt (pairedVariation f g 1 w) (H w) 0)

end Langlands.Stabilization.Local.WeightedCharacters
