import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.CompactCartanShiftCasimir
import Langlands.Representation.RealReductive.HarishChandraTensoring
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof

/-! # The bottom compact highest weight in the joint central translation space -/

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

/-- The joint generalized central eigenspace used for translation to `lam`
in the tensor product of two complex Lie modules. -/
abbrev compactCartanTranslationSpace (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (lam : 𝔱 →ₗ[ℝ] ℂ) (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) :
    Submodule ℂ (V ⊗[ℂ] F) :=
  generalizedEigenspace (tensorLieAction dV dF) (R.compactCartanCentralCharacter h𝔱 hΔ lam)

variable {ρV : Representation ℂ R.maximalCompact V} {ρF : Representation ℂ R.maximalCompact F}

/-- For a translation tensor whose occurring central parameters are positive
root shifts of `lam`, the bottom compact highest weight space is contained
in the joint generalized space at `lam`. -/
theorem bottomHighestWeightSpace_le_compactCartanTranslationSpace [FiniteDimensional ℂ F]
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hlam : ∀ X, (lam X).re = 0) (hdom : R.IsDominant 𝔱 Δ lam)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hR : R.IsInnerType) (hVGK : R.IsGKModule ρV dV) (hFGK : R.IsGKModule ρF dF)
    (hadm : IsAdmissibleGKModule ρV)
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
    R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) (tensorLieAction dV dF)
      (R.compactCartanLowestKTypeWeight Δ lam) ≤ R.compactCartanTranslationSpace h𝔱 hΔ lam dV dF := by
  have hTensor := isGKModule_tensor (harishChandraPair_isCompatible R) hVGK hFGK
  have hadmTensor := isAdmissibleGKModule_tensor hadm hFGK.2.1
  have hfin (x : V ⊗[ℂ] F) : FiniteDimensional ℂ
      (envelopingCenterOrbitSpan (tensorLieAction dV dF) x) :=
    isEnvelopingCenterFinite_of_admissible R hTensor hadmTensor
      (fun k z hz => innerTypeEnvelopingCenter A G R hR (k : G) z hz) x
  change _ ≤ generalizedEigenspace (tensorLieAction dV dF)
    (R.compactCartanCentralCharacter h𝔱 hΔ lam)
  rw [← R.maxGenEigenspace_traceCasimir_eq_generalizedEigenspace h𝔱 hΔ hlam hdom _ hfin hspectrum]
  refine le_trans (fun x hx => Module.End.mem_eigenspace_iff.mpr ?_)
    Module.End.eigenspace_le_maxGenEigenspace
  by_cases hx₀ : x = 0
  · simp [hx₀]
  · exact R.lift_traceCasimir_apply_of_two_rho_bottomTensor h𝔱 hΔ hlam dV dF
      hV hF hf hline hfn hJ hε hJf ha hx₀ hx

/-- A vector in the translation space is compact highest weight for the
restricted Lie action exactly when its underlying tensor is compact
highest weight. -/
theorem mem_compactCartanHighestWeightSpace_translationSpace_iff
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) (lam ν : 𝔱 →ₗ[ℝ] ℂ)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (x : R.compactCartanTranslationSpace h𝔱 hΔ lam dV dF) :
    x ∈ R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ)
      (generalizedEigenspaceLieAction R (d := tensorLieAction dV dF)
        (R.compactCartanCentralCharacter h𝔱 hΔ lam)) ν ↔
    (x : V ⊗[ℂ] F) ∈ R.compactCartanHighestWeightSpace
      (R.compactPositiveRoots Δ) (tensorLieAction dV dF) ν := by
  simp only [mem_compactCartanHighestWeightSpace, mem_compactCartanWeightSpace]
  constructor
  · rintro ⟨hw, hk⟩
    exact ⟨fun X => congrArg Subtype.val (hw X), fun α hα Y hY => congrArg Subtype.val (hk α hα Y hY)⟩
  · rintro ⟨hw, hk⟩
    exact ⟨fun X => Subtype.ext (hw X), fun α hα Y hY => Subtype.ext (hk α hα Y hY)⟩

/-- If the bottom compact highest weight space of the tensor is contained in the
translation space and is nonzero, the restricted Lie module has that
lowest compact highest weight with multiplicity one. -/
theorem hasLowestCompactCartanHighestWeight_of_translation [FiniteDimensional ℂ F]
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam : 𝔱 →ₗ[ℝ] ℂ}
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hV : R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ (lam + 2 • rho Δ)) dV)
    (hF : R.HasPositiveRootShiftWeights Δ (-(2 • rho Δ)) dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF (-(2 • rho Δ)) = ℂ ∙ f)
    (hsub : R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) (tensorLieAction dV dF)
      (R.compactCartanLowestKTypeWeight Δ lam) ≤ R.compactCartanTranslationSpace h𝔱 hΔ lam dV dF)
    (hbot : R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) (tensorLieAction dV dF)
      (R.compactCartanLowestKTypeWeight Δ lam) ≠ ⊥) :
    R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ lam)
      (generalizedEigenspaceLieAction R (d := tensorLieAction dV dF)
        (R.compactCartanCentralCharacter h𝔱 hΔ lam)) := by
  let r := rho Δ
  let ν := R.compactCartanLowestKTypeWeight Δ lam
  let ν₀ := R.compactCartanLowestKTypeWeight Δ (lam + 2 • r)
  have hνadd : ν₀ + -(2 • r) = ν := by
    dsimp only [ν₀, ν, compactCartanLowestKTypeWeight]
    abel
  let P := R.compactPositiveRoots Δ
  let χ := R.compactCartanCentralCharacter h𝔱 hΔ lam
  let d := generalizedEigenspaceLieAction R (d := tensorLieAction dV dF) χ
  let W := R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) ν
  let S := R.compactCartanHighestWeightSpace P d ν
  have ⟨X₀, _, hsys⟩ := hΔ
  have hpos (α) (hα : α ∈ Δ) : 0 < (α X₀).im :=
    (show α ∈ R.positiveRootsOf 𝔱 X₀ from hsys ▸ hα).2
  have hP : P ⊆ Δ := fun _ h => h.1
  obtain ⟨q, hqinj, hq, -⟩ := R.exists_bottomTensorWeightCoordinate X₀ hpos hP hV hF hf hline
  rw [hνadd] at hqinj hq
  let Q : W →ₗ[ℂ] R.compactCartanHighestWeightSpace P dV ν₀ :=
    (q.comp W.subtype).codRestrict _ (fun x => hq x.property)
  have hQ : Function.Injective Q := fun x y h =>
    Subtype.ext (hqinj x.property y.property (congrArg Subtype.val h))
  let _ := Module.finite_of_finrank_pos (show
    0 < Module.finrank ℂ (R.compactCartanHighestWeightSpace P dV ν₀) by rw [hV.1]; decide)
  let _ := Module.Finite.of_injective Q hQ
  have hW : Module.finrank ℂ W = 1 := by
    have hle := LinearMap.finrank_le_finrank_of_injective hQ
    rw [hV.1] at hle
    have hne := Submodule.one_le_finrank_iff.mpr (show W ≠ ⊥ from hbot)
    exact le_antisymm hle hne
  have hWS (x : R.compactCartanTranslationSpace h𝔱 hΔ lam dV dF) :
      x ∈ S ↔ (x : V ⊗[ℂ] F) ∈ W :=
    R.mem_compactCartanHighestWeightSpace_translationSpace_iff h𝔱 hΔ lam ν dV dF x
  let e : S ≃ₗ[ℂ] W :=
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
  change μ = ν₀ + -(2 • r) + roots.sum at he
  rw [hνadd] at he
  exact ⟨roots, hroots, he⟩

end Langlands.RealReductive.RealReductiveGroup
