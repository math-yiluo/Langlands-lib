import Langlands.Stabilization.Local.Archimedean.GammaOneSeparation
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Detecting the stable image of a multiplier tensor (MW IX.7.3) -/

noncomputable section
open Classical Filter Topology
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Archimedean

universe v j e d g t

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : Type e} {U : Submodule ℂ (E → ℂ)}

/-- Presentations of the multipliers by shifted coroot products, together with
the allowed exceptional equations in the relative parameter space. -/
structure GammaPresentation (U : Submodule ℂ (E → ℂ)) (V : Type v)
    [NormedAddCommGroup V] [NormedSpace ℂ V] where
  axis : E → V
  rank : ℕ
  pos : 0 < rank
  direction : V
  args : Set ((V →L[ℂ] ℂ) × ℂ)
  exceptional : Set ((V →L[ℂ] ℂ) × ℂ)
  oriented : ∀ a ∈ args, 0 < (a.1 direction).re ∧ a.2.re = 0
  terms : U → Finset (GammaMonomial V)
  coeff : U → GammaMonomial V → ℂ
  factors : ∀ u, ∀ b ∈ terms u, ↑b ⊆ args ∧ b.card = rank
  coords : ∀ u, ∀ b ∈ terms u, ∀ A H : GammaMonomial V,
    ↑A ⊆ args → ↑H ⊆ exceptional → GammaCoordinates A H b rank
  expands : ∀ u : U, ∀ x, u.val x = ∑ b ∈ terms u, coeff u b * gammaOneProduct b (axis x)

namespace GammaPresentation

variable (P : GammaPresentation U V)
  {D : Type d} [AddCommGroup D] [Module ℂ D] {D₀ : Submodule ℂ D}
  {J : Type j} (β : Module.Basis J ℂ (D ⧸ D₀)) {G : Type g}
  {τ : Type t} (types : Finset τ → Set G) (I : J → G → V → ℂ)

/-- Simultaneous coordinate interpolation on tests with zero stable image.
One finite type bound suffices on the complement of the exceptional set. -/
def Interpolates : Prop :=
  ∀ s : Finset J, ∃ (Ω : Finset τ) (H : GammaMonomial V), ↑H ⊆ P.exceptional ∧
    ∀ z, (∀ h ∈ H, h.1 z + h.2 ≠ 0) → ∀ i ∈ s, ∃ f ∈ types Ω,
      I i f z = 1 ∧ ∀ j ∈ s, j ≠ i → I j f z = 0

/-- The meromorphic pairing with unstable tests has only finitely many possible
polar hyperplanes for each fixed finite set of types. Equality with a local
holomorphic representative is required only where all factors are regular. -/
def FinitePoles (σ : U ⊗[ℂ] D) : Prop :=
  ∀ c : J →₀ U, (c.sum fun i u => u ⊗ₜ[ℂ] β i) = D₀.mkQ.lTensor (↥U) σ →
    ∀ Ω, ∃ H : GammaMonomial V, ↑H ⊆ P.exceptional ∧
      ∀ f ∈ types Ω, ∀ z, (∀ h ∈ H, h.1 z + h.2 ≠ 0) →
        ∃ r : V → ℂ, AnalyticAt ℂ r z ∧
          ∀ᶠ w in 𝓝 z, (∀ j ∈ c.support, ∀ b ∈ P.terms (c j), ∀ a ∈ b,
            ∀ k : ℤ, k ≠ 0 → a.1 w + a.2 ≠ k) →
            r w = ∑ j ∈ c.support, I j f w *
              ∑ b ∈ P.terms (c j), P.coeff (c j) b * gammaOneProduct b w

end GammaPresentation

/-- MW IX.7.3, (4)–(5) and the stable image conclusion, for either the elliptic
or the tempered distribution space. -/
def SigmaStabilityStatement : Prop :=
  GammaOneSeparationStatement.{v,j} →
  ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {E : Type e} {U : Submodule ℂ (E → ℂ)} (P : GammaPresentation U V)
    {D : Type d} [AddCommGroup D] [Module ℂ D] (D₀ : Submodule ℂ D)
    {J : Type j} (β : Module.Basis J ℂ (D ⧸ D₀))
    {G : Type g} {τ : Type t} (types : Finset τ → Set G) (I : J → G → V → ℂ),
    (∀ j f z, AnalyticAt ℂ (I j f) z) → P.Interpolates types I →
    ∀ σ : U ⊗[ℂ] D, P.FinitePoles β types I σ →
      σ ∈ LinearMap.range (D₀.subtype.lTensor (↥U))

end Langlands.Stabilization.Local.Archimedean
