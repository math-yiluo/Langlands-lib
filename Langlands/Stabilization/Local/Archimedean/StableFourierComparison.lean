import Langlands.Stabilization.Local.Archimedean.GammaContinuation
import Langlands.Stabilization.Local.Archimedean.SigmaStability
import Langlands.Stabilization.Local.Archimedean.RhoSpectrum

/-! # The Fourier comparison on the unstable kernel (MW IX.7.3) -/

noncomputable section
open Langlands.Stabilization.Local.WeightedReal
open scoped SchwartzMap TensorProduct

namespace Langlands.Stabilization.Local.Archimedean

universe e v j d g m t

/-- The values of `F` on the imaginary axis are Schwartz with Fourier transform `y`. -/
def HeightSpectrum {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : Type v} (axis : E → V) (y : E → ℂ) (F : V → ℂ) : Prop :=
  ∃ φ : 𝓢(E, ℂ), (∀ t, F (axis t) = φ t) ∧ ∀ X, heightCoefficient φ X = y X

/-- Test coordinates for a basis of the quotient by the stable distributions.
`types` ranges over unstable tests of bounded compact types. -/
structure EllipticTests {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] {U : Submodule ℂ (E → ℂ)}
    (P : GammaPresentation U V) {D : Type d} [AddCommGroup D] [Module ℂ D]
    (D₀ : Submodule ℂ D) {G : Type g} [AddCommGroup G] [Module ℂ G]
    (K : Submodule ℂ G) {M : Type m} [AddCommGroup M] [Module ℂ M]
    (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(E, ℂ)) (R : G →ₗ[ℂ] M) (J : Type j) (τ : Type t) where
  lines : AxisLines P.axis
  stable : ∀ d ∈ D₀, ∀ f ∈ K, I d (R f) = 0
  β : Module.Basis J ℂ (D ⧸ D₀)
  rep : J → D
  liftRep : ∀ j, D₀.mkQ (rep j) = β j
  types : Finset τ → Set G
  unstable : ∀ Ω, types Ω ⊆ K
  eval : J → G → V → ℂ
  entire : ∀ j f z, AnalyticAt ℂ (eval j f) z
  onAxis : ∀ j f, f ∈ K → ∀ t, eval j f (P.axis t) = I (rep j) (R f) t
  interpolation : P.Interpolates types eval

/-- From the compact spectral hypotheses and the height identity, recover the
axis comparison (3), the uniform pole bound (4), the stable tensor image and
vanishing of the rational pairing on the unstable kernel. -/
def StableFourierComparisonStatement : Prop :=
  GammaOneStatement → GammaContinuationStatement.{e,v,j} →
  GammaOneSeparationStatement.{v,j} → SigmaStabilityStatement.{v,j,e,d,g,t} →
  ∀ {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {U : Submodule ℂ (E → ℂ)} (P : GammaPresentation U V)
    (hU : ∀ u : U, Function.HasTemperateGrowth u.val)
    {D : Type d} [AddCommGroup D] [Module ℂ D] (D₀ : Submodule ℂ D)
    {G : Type g} [AddCommGroup G] [Module ℂ G] (K : Submodule ℂ G)
    {M : Type m} [AddCommGroup M] [Module ℂ M]
    (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(E, ℂ)) (R : G →ₗ[ℂ] M) {J : Type j} {τ : Type t}
    (T : EllipticTests P D₀ K I R J τ) (σ : U ⊗[ℂ] D) (Y Z : G → E → ℂ),
    (∀ f ∈ K, ∃ C, HeightSpectrum P.axis (Y f) C ∧ ∀ z, AnalyticAt ℂ C z) →
    (∀ Ω, ∃ H : GammaMonomial V, ↑H ⊆ P.exceptional ∧ ∀ f ∈ T.types Ω,
      ∃ B, HeightSpectrum P.axis (Z f) B ∧
        ∀ z, (∀ h ∈ H, h.1 z + h.2 ≠ 0) → AnalyticAt ℂ B z) →
    (∀ f ∈ K, ∀ X, Y f X = Z f X + heightCoefficient (rhoPairing U hU I (R f) σ) X) →
    (∀ f ∈ K, ∀ C B, HeightSpectrum P.axis (Y f) C → HeightSpectrum P.axis (Z f) B →
      ∀ t, C (P.axis t) = B (P.axis t) + rhoPairing U hU I (R f) σ t) ∧
    P.FinitePoles T.β T.types T.eval σ ∧ σ ∈ LinearMap.range (D₀.subtype.lTensor (↥U)) ∧
    ∀ f ∈ K, rhoPairing U hU I (R f) σ = 0

end Langlands.Stabilization.Local.Archimedean
