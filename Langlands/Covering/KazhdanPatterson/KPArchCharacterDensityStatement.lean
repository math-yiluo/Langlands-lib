import Langlands.Global.ArchimedeanRealReductive
import Langlands.Representation.Archimedean.HarishChandraRegularCharacter
import Langlands.Representation.RealReductive.FiniteCover

/-! # Character densities on finite covers of infinite adelic general linear groups -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Langlands.Archimedean Langlands.RealReductive Langlands.Global
open Langlands.Analysis Langlands.Analysis.OperatorIdeals MeasureTheory
open scoped Manifold ContDiff

/-- In any finite-dimensional Lie group atlas, characters of irreducible
unitary representations admissible at the lifted maximal compact have
locally integrable representatives against Haar measure. -/
def KPArchCharacterDensityStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ)
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (p : Γ →* InfiniteAdelicGL K r), IsFiniteCentralCover p →
  let U := (infiniteAdelicGLRealReductive K r).maximalCompact.comap p
  IsCompact (U : Set Γ) ∧ (∀ L : Subgroup Γ, IsCompact (L : Set Γ) → U ≤ L → L = U) ∧
  ∀ [T2Space Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    (μ : Measure Γ) [μ.IsHaarMeasure]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E Γ] [LieGroup 𝓘(ℝ, E) ∞ Γ]
    (π : IrreducibleUnitaryHilbertRepresentation.{0,0} Γ U),
    ∃ Θ : Γ → ℂ, LocallyIntegrable Θ μ ∧
    ∀ b : ManifoldTestFunction 𝓘(ℝ, E) Γ,
      IsTraceClass (π.integratedAction 𝓘(ℝ, E) μ b) ∧
      operatorTrace (π.integratedAction 𝓘(ℝ, E) μ b) = ∫ x, b.val x * Θ x ∂μ

end Langlands.KazhdanPatterson
