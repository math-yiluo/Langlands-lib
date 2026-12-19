import Langlands.LocalField.ResidueNormalization
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Haar measure under a map that is triangular along a filtration -/

namespace Langlands.Endoscopy.Weighted

open MeasureTheory

universe s l

/-- Let `V` be a finite dimensional vector space over a nonarchimedean local field,
with its module topology, Borel sets and an additive Haar measure `μ`. Let
`V = W 0 ⊇ W 1 ⊇ ⋯ ⊇ W r = 0` be a filtration by subspaces, and let `A` be an
injective linear map preserving every `W i`. Suppose `Φ : V → V` is measurable and
triangular with linear part `A`: for `w ∈ W i`, `Φ (y + w) - Φ y - A w ∈ W (i + 1)`.
Then `Φ` is bijective and scales `μ` by `|det A|⁻¹`: `μ.map Φ = |det A|⁻¹ • μ`. -/
def UnipotentBijectionStatement : Prop :=
  ∀ {F : Type s} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {V : Type l} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (W : ℕ → Submodule F V) (r : ℕ),
    W 0 = ⊤ → W r = ⊥ → Antitone W →
    ∀ (A : V →ₗ[F] V), (∀ i, ∀ w ∈ W i, A w ∈ W i) → Function.Injective A →
    ∀ (Φ : V → V), Measurable Φ →
    (∀ i y, ∀ w ∈ W i, Φ (y + w) - Φ y - A w ∈ W (i + 1)) →
    Function.Bijective Φ ∧
      μ.map Φ =
        ENNReal.ofReal ((LocalField.residueNormalizedAbsoluteValue F (LinearMap.det A))⁻¹) • μ

end Langlands.Endoscopy.Weighted
