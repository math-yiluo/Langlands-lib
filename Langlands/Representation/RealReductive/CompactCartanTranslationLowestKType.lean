import Langlands.Representation.RealReductive.CompactCartanBottomTranslation
import Langlands.Representation.RealReductive.CompactCartanFiniteHighestWeight
import Langlands.Representation.RealReductive.CompactCartanLowestKTypeTensor

/-! # The lowest compact highest weight under singular translation -/

noncomputable section

open Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]

local notation "L" => R.complexLieAlgebra

/-- The compact highest weight space for the predicted bottom weight at `lam`,
taken in the full tensor product. -/
abbrev compactCartanBottomTensorHighestWeightSpace (Δ : Set (𝔱 →ₗ[ℝ] ℂ))
    (lam : 𝔱 →ₗ[ℝ] ℂ) (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) :
    Submodule ℂ (V ⊗[ℂ] F) :=
  R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) (tensorLieAction dV dF)
    (R.compactCartanLowestKTypeWeight Δ lam)

variable {ρV : Representation ℂ R.maximalCompact V} {ρF : Representation ℂ R.maximalCompact F}

/-- The tensor product at the `2ρ` shift contains its predicted bottom compact
highest weight when the target parameter is nondegenerate. -/
theorem compactCartanBottomTensorHighestWeightSpace_ne_bot [ConnectedSpace G]
    [FiniteDimensional ℂ F] (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hdom : R.IsDominant 𝔱 Δ lam)
    (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) (hnd : R.IsNondegenerateParameter 𝔱 lam Δ)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hVGK : R.IsGKModule ρV dV)
    (hV : R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ (lam + 2 • rho Δ)) dV)
    (hF : R.HasPositiveRootShiftWeights Δ (-(2 • rho Δ)) dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF (-(2 • rho Δ)) = ℂ ∙ f) :
    R.compactCartanBottomTensorHighestWeightSpace Δ lam dV dF ≠ ⊥ := by
  have hν := R.isCompactCartanDominantIntegralWeight_lowestKTypeWeight
    R.isInnerType_of_connectedSpace h𝔱 hΔ hdom hint hnd
  obtain ⟨W, _, _, _, dW, w, hw₀, hw⟩ :=
    R.exists_finiteDimensional_compactCartanHighestWeightModule h𝔱 hΔ hν
  have he : R.compactCartanLowestKTypeWeight Δ lam - -(2 • rho Δ) =
      R.compactCartanLowestKTypeWeight Δ (lam + 2 • rho Δ) := by
    unfold compactCartanLowestKTypeWeight
    abel
  have hmem : f ∈ R.compactCartanWeightSpace dF (-(2 • rho Δ)) := by
    rw [hline]
    exact Submodule.mem_span_singleton_self f
  exact R.compactCartanHighestWeightSpace_tensor_ne_bot_of_finite_compact_type h𝔱 hΔ
    dV hVGK dW dF (he.symm ▸ hV.1) hw₀ hf hw hmem hF

/-- The bottom compact highest weight of a nondegenerate target occurs once in
the singular translation of the `2ρ` seed, under the central spectrum hypothesis. -/
theorem hasLowestCompactCartanHighestWeight_of_two_rho_translation [ConnectedSpace G]
    [FiniteDimensional ℂ F] (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hdom : R.IsDominant 𝔱 Δ lam)
    (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) (hnd : R.IsNondegenerateParameter 𝔱 lam Δ)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hVGK : R.IsGKModule ρV dV) (hFGK : R.IsGKModule ρF dF) (hadm : IsAdmissibleGKModule ρV)
    (hV : R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ (lam + 2 • rho Δ)) dV)
    (hF : R.HasPositiveRootShiftWeights Δ (-(2 • rho Δ)) dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF (-(2 • rho Δ)) = ℂ ∙ f)
    (hfn : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), dF Y f = 0)
    {J : Module.End ℂ F} {ε : ℂ} (hJ : R.IsCartanInvolutionOn dF J)
    (hε : ε ≠ 0) (hJf : J f = ε • f)
    (ha : ∀ y : V, UniversalEnvelopingAlgebra.lift ℂ dV
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) y =
        R.compactCartanCasimirValue Δ (lam + 2 • rho Δ) • y)
    (hspectrum : R.HasPositiveRootShiftSpectrum h𝔱 hΔ lam (tensorLieAction dV dF)) :
    R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ lam)
      (generalizedEigenspaceLieAction R (d := tensorLieAction dV dF)
        (R.compactCartanCentralCharacter h𝔱 hΔ lam)) := by
  have hbot := R.compactCartanBottomTensorHighestWeightSpace_ne_bot h𝔱 hΔ hdom hint hnd
    dV dF hVGK hV hF hf hline
  have hsub := R.bottomHighestWeightSpace_le_compactCartanTranslationSpace h𝔱 hΔ
    (R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho h𝔱 hΔ hint) hdom dV dF
    R.isInnerType_of_connectedSpace hVGK hFGK hadm hV hF hf hline hfn hJ hε hJf ha hspectrum
  exact R.hasLowestCompactCartanHighestWeight_of_translation h𝔱 hΔ dV dF hV hF hf hline hsub hbot

end Langlands.RealReductive.RealReductiveGroup
