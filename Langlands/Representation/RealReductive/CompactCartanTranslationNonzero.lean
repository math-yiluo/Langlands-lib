import Langlands.Representation.RealReductive.CompactCartanShiftSpectrum
import Langlands.Representation.RealReductive.CompactCartanTranslationLowestKType

/-! # The multiplicity-one lowest K-type in compact Cartan translation -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w s

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]

local notation "L" => R.complexLieAlgebra
local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The diagonal Lie action restricted to the compact Cartan translation space. -/
abbrev compactCartanTranslationLieAction (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (lam : W) (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (R.compactCartanTranslationSpace h𝔱 hΔ lam dV dF) :=
  generalizedEigenspaceLieAction R (d := tensorLieAction dV dF)
    (R.compactCartanCentralCharacter h𝔱 hΔ lam)

/-- The translation at a nondegenerate parameter has the prescribed lowest K-type and is nonzero
when the regular seed has the corresponding lowest K-type and scalar central action. -/
theorem hasLowestCompactCartanHighestWeight_and_ne_bot_of_two_rho_translation [ConnectedSpace G]
    [FiniteDimensional ℂ F] (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam : W} (hdom : R.IsDominant 𝔱 Δ lam)
    (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) (hnd : R.IsNondegenerateParameter 𝔱 lam Δ)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    {ρV : Representation ℂ R.maximalCompact V} {ρF : Representation ℂ R.maximalCompact F}
    (hVGK : R.IsGKModule ρV dV) (hFGK : R.IsGKModule ρF dF) (hadm : IsAdmissibleGKModule ρV)
    (hV : R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ (lam + 2 • rho Δ)) dV)
    (hχ : HasSpecifiedInfinitesimalCharacter R dV
      (R.compactCartanCentralCharacter h𝔱 hΔ (lam + 2 • rho Δ)))
    (hF : R.HasPositiveRootShiftWeights Δ (-(2 • rho Δ)) dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF (-(2 • rho Δ)) = ℂ ∙ f)
    (hfn : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), dF Y f = 0)
    {J : Module.End ℂ F} {ε : ℂ} (hJ : R.IsCartanInvolutionOn dF J)
    (hε : ε ≠ 0) (hJf : J f = ε • f) :
    R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ lam) (R.compactCartanTranslationLieAction h𝔱 hΔ lam dV dF) ∧
      R.compactCartanTranslationSpace h𝔱 hΔ lam dV dF ≠ ⊥ := by
  have him := R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho h𝔱 hΔ
    (R.isAnalyticallyIntegral_add_two_rho_sub_rho h𝔱 hΔ hint)
  have ha (v : V) : UniversalEnvelopingAlgebra.lift ℂ dV (R.traceCasimir : U) v =
      R.compactCartanCasimirValue Δ (lam + 2 • rho Δ) • v := by
    rw [hχ R.traceCasimir, R.compactCartanCentralCharacter_traceCasimir h𝔱 hΔ him,
      Algebra.algebraMap_eq_smul_one]
    rfl
  have hspectrum := R.hasPositiveRootShiftSpectrum_of_centralAction h𝔱 hΔ lam (2 • rho Δ) dV dF hχ hF
  have hlow := R.hasLowestCompactCartanHighestWeight_of_two_rho_translation h𝔱 hΔ hdom hint hnd
    dV dF hVGK hFGK hadm hV hF hf hline hfn hJ hε hJf ha hspectrum
  refine ⟨hlow, fun hz => ?_⟩
  have : Subsingleton (R.compactCartanTranslationSpace h𝔱 hΔ lam dV dF) := by
    rw [hz]
    infer_instance
  have hdim := hlow.1
  rw [Module.finrank_zero_of_subsingleton] at hdim
  exact Nat.zero_ne_one hdim

end Langlands.RealReductive.RealReductiveGroup
