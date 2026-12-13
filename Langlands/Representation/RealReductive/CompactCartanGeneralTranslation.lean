import Langlands.Representation.RealReductive.CompactCartanGeneralShiftCasimir

/-! # Lowest compact type for translation by an arbitrary integral shift -/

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

set_option maxHeartbeats 600000 in
/-- The translation at a nondegenerate parameter has the prescribed lowest K-type and is nonzero
when the regular seed has the corresponding lowest K-type and scalar central action. -/
theorem hasLowestCompactCartanHighestWeight_of_integral_translation [ConnectedSpace G]
    [FiniteDimensional ℂ F] (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam mu : W} (hmu : R.IsAnalyticallyIntegral 𝔱 mu) (hdom : R.IsDominant 𝔱 Δ lam)
    (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) (hnd : R.IsNondegenerateParameter 𝔱 lam Δ)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    {ρV : Representation ℂ R.maximalCompact V} {ρF : Representation ℂ R.maximalCompact F}
    (hVGK : R.IsGKModule ρV dV) (hFGK : R.IsGKModule ρF dF) (hadm : IsAdmissibleGKModule ρV)
    (hV : R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ (lam + mu)) dV)
    (hχ : HasSpecifiedInfinitesimalCharacter R dV
      (R.compactCartanCentralCharacter h𝔱 hΔ (lam + mu)))
    (hF : R.HasPositiveRootShiftWeights Δ (-mu) dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF (-mu) = ℂ ∙ f)
    (hfn : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), dF Y f = 0)
    {J : Module.End ℂ F} {ε : ℂ} (hJ : R.IsCartanInvolutionOn dF J)
    (hε : ε ≠ 0) (hJf : J f = ε • f) :
    R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ lam) (R.compactCartanTranslationLieAction h𝔱 hΔ lam dV dF) := by
  have hlam := R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho h𝔱 hΔ hint
  have hm := R.re_eq_zero_of_isAnalyticallyIntegral h𝔱 hmu
  have him (X : 𝔱) : ((lam + mu) X).re = 0 := by simp [hlam, hm]
  have ha (v : V) : UniversalEnvelopingAlgebra.lift ℂ dV (R.traceCasimir : U) v =
      R.compactCartanCasimirValue Δ (lam + mu) • v := by
    rw [hχ R.traceCasimir, R.compactCartanCentralCharacter_traceCasimir h𝔱 hΔ him,
      Algebra.algebraMap_eq_smul_one]
    rfl
  have hspectrum := R.hasPositiveRootShiftSpectrum_of_centralAction h𝔱 hΔ lam mu dV dF hχ hF
  have hν := R.isCompactCartanDominantIntegralWeight_lowestKTypeWeight
    R.isInnerType_of_connectedSpace h𝔱 hΔ hdom hint hnd
  obtain ⟨E, _, _, _, dW, w, hw₀, hw⟩ :=
    R.exists_finiteDimensional_compactCartanHighestWeightModule h𝔱 hΔ hν
  have he : R.compactCartanLowestKTypeWeight Δ lam - -mu =
      R.compactCartanLowestKTypeWeight Δ (lam + mu) := by
    unfold compactCartanLowestKTypeWeight
    abel
  have hmem : f ∈ R.compactCartanWeightSpace dF (-mu) := by
    rw [hline]
    exact Submodule.mem_span_singleton_self f
  have hbot := R.compactCartanHighestWeightSpace_tensor_ne_bot_of_finite_compact_type h𝔱 hΔ
    dV hVGK dW dF (he.symm ▸ hV.1) hw₀ hf hw hmem hF

  have hTensor := isGKModule_tensor (harishChandraPair_isCompatible R) hVGK hFGK
  have hadmTensor := isAdmissibleGKModule_tensor hadm hFGK.2.1
  have hfin (x : V ⊗[ℂ] F) : FiniteDimensional ℂ
      (envelopingCenterOrbitSpan (tensorLieAction dV dF) x) :=
    isEnvelopingCenterFinite_of_admissible R hTensor hadmTensor
      (fun k z hz => innerTypeEnvelopingCenter A G R R.isInnerType_of_connectedSpace (k : G) z hz) x
  have hsub : R.compactCartanBottomTensorHighestWeightSpace Δ lam dV dF ≤
      R.compactCartanTranslationSpace h𝔱 hΔ lam dV dF := by
    change _ ≤ generalizedEigenspace (tensorLieAction dV dF)
      (R.compactCartanCentralCharacter h𝔱 hΔ lam)
    rw [← R.maxGenEigenspace_traceCasimir_eq_generalizedEigenspace h𝔱 hΔ hlam hdom _ hfin hspectrum]
    refine le_trans (fun x hx => Module.End.mem_eigenspace_iff.mpr ?_)
      Module.End.eigenspace_le_maxGenEigenspace
    by_cases hx₀ : x = 0
    · simp [hx₀]
    · exact R.lift_traceCasimir_apply_of_shift_bottomTensor h𝔱 hΔ hlam hm dV dF
        hV hF hf hline hfn hJ hε hJf ha hx₀ hx
  let ν := R.compactCartanLowestKTypeWeight Δ lam
  let ν₀ := R.compactCartanLowestKTypeWeight Δ (lam + mu)
  have hνadd : ν₀ + -mu = ν := by
    dsimp only [ν₀, ν, compactCartanLowestKTypeWeight]
    abel
  let P := R.compactPositiveRoots Δ
  let χ := R.compactCartanCentralCharacter h𝔱 hΔ lam
  let d := generalizedEigenspaceLieAction R (d := tensorLieAction dV dF) χ
  let Wt := R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) ν
  let S := R.compactCartanHighestWeightSpace P d ν
  have ⟨X₀, _, hsys⟩ := hΔ
  have hpos (α) (hα : α ∈ Δ) : 0 < (α X₀).im :=
    (show α ∈ R.positiveRootsOf 𝔱 X₀ from hsys ▸ hα).2
  have hP : P ⊆ Δ := fun _ h => h.1
  obtain ⟨q, hqinj, hq, -⟩ := R.exists_bottomTensorWeightCoordinate X₀ hpos hP hV hF hf hline
  rw [hνadd] at hqinj hq
  let Q : Wt →ₗ[ℂ] R.compactCartanHighestWeightSpace P dV ν₀ :=
    (q.comp Wt.subtype).codRestrict _ (fun x => hq x.property)
  have hQ : Function.Injective Q := fun x y h =>
    Subtype.ext (hqinj x.property y.property (congrArg Subtype.val h))
  let _ := Module.finite_of_finrank_pos (show
    0 < Module.finrank ℂ (R.compactCartanHighestWeightSpace P dV ν₀) by rw [hV.1]; decide)
  let _ := Module.Finite.of_injective Q hQ
  have hW : Module.finrank ℂ Wt = 1 := by
    have hle := LinearMap.finrank_le_finrank_of_injective hQ
    rw [hV.1] at hle
    have hne := Submodule.one_le_finrank_iff.mpr (show Wt ≠ ⊥ from hbot)
    exact le_antisymm hle hne
  have hWS (x : R.compactCartanTranslationSpace h𝔱 hΔ lam dV dF) :
      x ∈ S ↔ (x : V ⊗[ℂ] F) ∈ Wt :=
    R.mem_compactCartanHighestWeightSpace_translationSpace_iff h𝔱 hΔ lam ν dV dF x
  let e : S ≃ₗ[ℂ] Wt :=
    { toFun := fun x => ⟨x.1.1, (hWS x.1).mp x.2⟩
      invFun := fun x => ⟨⟨x.1, hsub x.2⟩, (hWS _).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨e.finrank_eq.trans hW, ?_⟩
  intro μ hμ
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have hμTensor : R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) μ ≠ ⊥ := by
    apply (R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) μ).ne_bot_iff.mpr
    exact ⟨x.1, (R.mem_compactCartanHighestWeightSpace_translationSpace_iff h𝔱 hΔ lam μ dV dF x).mp hx,
      fun h => hx₀ (Subtype.ext h)⟩
  have hshift := (R.tensor_highestWeightSpace_finrank_le_one_and_shift X₀ hpos hP hV hF hf hline).2
  obtain ⟨roots, hroots, he⟩ := hshift μ hμTensor
  change μ = ν₀ + -mu + roots.sum at he
  rw [hνadd] at he
  exact ⟨roots, hroots, he⟩

end Langlands.RealReductive.RealReductiveGroup
