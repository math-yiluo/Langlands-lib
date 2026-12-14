import Langlands.Representation.RealReductive.CompactCartanMinimalShift
import Langlands.Representation.RealReductive.CompactHighestInduction
import Langlands.Representation.RealReductive.CompactCartanGeneralTranslation

/-! # Minimal compact weights and tensor occurrence -/
noncomputable section

set_option autoImplicit false

open Langlands.Archimedean
open scoped TensorProduct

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
/-- A compact highest weight which occurs and minimizes imaginary evaluation at `X₀`. -/
def IsMinimalCompactWeight (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (X₀ : 𝔱) (ν : 𝔱 →ₗ[ℝ] ℂ)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) dV ν ≠ ⊥ ∧
  R.HasCompactHeightBound (R.compactPositiveRoots Δ) X₀ ν dV

variable [ConnectedSpace G] [FiniteDimensional ℂ F]

/-- The tensor occurrence for a lowest weight of a finite factor holds with
arbitrary multiplicity of the starting compact highest weight. -/
theorem tensor_highest_ne_bot_of_dominant
    (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ)
    {ρV : Representation ℂ R.maximalCompact V} (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hV : R.IsGKModule ρV dV) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) {ν η : W}
    (hne : R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) dV (ν - η) ≠ ⊥)
    (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν)
    {f : F} (hf₀ : f ≠ 0) (hf : f ∈ R.compactCartanWeightSpace dF η)
    (hF : R.HasPositiveRootShiftWeights Δ η dF) :
    R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) (tensorLieAction dV dF) ν ≠ ⊥ := by
  obtain ⟨E, _, _, _, dW, w, hw₀, hw⟩ :=
    R.exists_finiteDimensional_compactCartanHighestWeightModule ht hd hν
  have hσ : R.IsKTypeDifferential ρV (dV.comp R.kAlgebra.incl) :=
    ⟨hV.2.1, fun γ Y => hV.2.2.1 γ Y⟩
  rw [← R.compactCartanKHighestWeightSpace_restrict ht] at hne
  intro hbot
  refine hne (eq_bot_iff.mpr (compactHighest_le_of_simple ht hσ hV.1 _ ?_))
  intro S hS hC x hxC
  by_cases hxC₀ : x = 0
  · rw [hxC₀]; exact Submodule.zero_mem _
  exfalso
  refine absurd hbot ?_
  let C := S.toSubmodule
  let dC := hσ.subaction S
  obtain ⟨z, hz, hz₀⟩ := (Submodule.ne_bot_iff _).mp
    (R.compactCartanKHighestWeightSpace_tensor_ne_bot_of_finite ht hd dC hC dW dF
      hxC₀ hw₀ hf₀ hxC hw hf hF)
  let j : C ⊗[ℂ] F →ₗ[ℂ] V ⊗[ℂ] F := TensorProduct.map C.subtype LinearMap.id
  have hj : Function.Injective j :=
    TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Function.injective_id
  have hcomm (Y : R.kAlgebra) (t : C ⊗[ℂ] F) :
      j (tensorLieAction dC (dF.comp R.kAlgebra.incl) Y t) =
        ((tensorLieAction dV dF).comp R.kAlgebra.incl) Y (j t) := by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      change (TensorProduct.map C.subtype LinearMap.id)
        (tensorLieAction dC (dF.comp R.kAlgebra.incl) Y (x ⊗ₜ[ℂ] y)) =
        tensorLieAction dV dF (Y : L) (TensorProduct.map C.subtype LinearMap.id (x ⊗ₜ[ℂ] y))
      rw [tensorLieAction_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, tensorLieAction_tmul]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← R.compactCartanKHighestWeightSpace_restrict ht]
  exact (Submodule.ne_bot_iff _).mpr ⟨j z,
    R.map_mem_compactCartanKHighestWeightSpace_of_intertwines ht hcomm hz,
    fun he => hz₀ (hj (he.trans (map_zero j).symm))⟩

set_option maxHeartbeats 600000 in
/-- A strictly dominant downward translation rules out any positive displacement
of a minimal compact weight if the translated weight is compact dominant integral. -/
theorem eq_nil_of_minimalCompactWeight
    (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ)
    {lam μ : W} (hlam : ∀ X, (lam X).re = 0) (hdom : R.IsDominant 𝔱 Δ lam)
    (him : ∀ X, (μ X).re = 0) (hμ : R.IsStrictlyDominant 𝔱 Δ μ)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    {ρV : Representation ℂ R.maximalCompact V} {ρF : Representation ℂ R.maximalCompact F}
    (hVGK : R.IsGKModule ρV dV) (hFGK : R.IsGKModule ρF dF) (hadm : IsAdmissibleGKModule ρV)
    (hχ : HasSpecifiedInfinitesimalCharacter R dV
      (R.compactCartanCentralCharacter ht hd (lam + μ)))
    {X₀ : 𝔱} (hpos : ∀ α ∈ Δ, 0 < (α X₀).im) {roots : List (W)} (hr : ∀ a ∈ roots, a ∈ Δ)
    (hV : R.IsMinimalCompactWeight Δ X₀
      (R.compactCartanLowestKTypeWeight Δ (lam + μ) + roots.sum) dV)
    (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ
      (R.compactCartanLowestKTypeWeight Δ lam + roots.sum))
    (hF : R.HasPositiveRootShiftWeights Δ (-μ) dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF (-μ) = ℂ ∙ f)
    (hfn : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), dF Y f = 0)
    {J : Module.End ℂ F} {ε : ℂ} (hJ : R.IsCartanInvolutionOn dF J)
    (hε : ε ≠ 0) (hJf : J f = ε • f) : roots = [] := by
  have he : R.compactCartanLowestKTypeWeight Δ lam + roots.sum - -μ =
      R.compactCartanLowestKTypeWeight Δ (lam + μ) + roots.sum := by
    unfold compactCartanLowestKTypeWeight
    abel
  have hmem : f ∈ R.compactCartanWeightSpace dF (-μ) := hline ▸ Submodule.mem_span_singleton_self f
  obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff _).mp
    (R.tensor_highest_ne_bot_of_dominant ht hd dV hVGK dF (he.symm ▸ hV.1) hν hf hmem hF)
  have hβ (X : 𝔱) : (roots.sum X).re = 0 := by
    let evalRe : (W) →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ LinearMap.applyₗ X
    change evalRe roots.sum = 0
    rw [map_list_sum]
    apply List.sum_eq_zero
    intro r hr'
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hr'
    exact (compactCartanRootNegation R 𝔱 ht α (hd.isRoot R 𝔱 (hr α hα))).1 X
  have hadd (X : 𝔱) : ((lam + μ) X).re = 0 := by simp [hlam, him]
  have ha (v : V) : UniversalEnvelopingAlgebra.lift ℂ dV (R.traceCasimir : U) v =
      R.compactCartanCasimirValue Δ (lam + μ) • v := by
    rw [hχ R.traceCasimir, R.compactCartanCentralCharacter_traceCasimir ht hd hadd,
      Algebra.algebraMap_eq_smul_one]
    rfl
  have hs := R.hasPositiveRootShiftSpectrum_of_centralAction ht hd lam μ dV dF hχ hF
  have htens := isGKModule_tensor (harishChandraPair_isCompatible R) hVGK hFGK
  have hadmt := isAdmissibleGKModule_tensor hadm hFGK.2.1
  have hfin (y : V ⊗[ℂ] F) : FiniteDimensional ℂ
      (envelopingCenterOrbitSpan (tensorLieAction dV dF) y) :=
    isEnvelopingCenterFinite_of_admissible R htens hadmt
      (fun k z hz => innerTypeEnvelopingCenter A G R R.isInnerType_of_connectedSpace (k : G) z hz) y
  have hcas := R.lift_traceCasimir_apply_of_minimalShift ht hd hlam him hβ dV dF
    hpos hV.2 hF hf hline hfn hJ hε hJf ha hx
  have hle := R.traceCasimir_re_ge_of_positiveRootShiftSpectrum ht hd hlam hdom _ hfin hs hx₀ hcas
  by_contra hne
  exact hle.not_gt (R.minimalTensorCasimirValue_lt ht lam hμ hr hne)

end Langlands.RealReductive.RealReductiveGroup
