import Langlands.Endoscopy.LieGlobal.RationalWeil
import Langlands.Endoscopy.LieGlobal.WeilProductProof

/-! # Transport of the Weil product to local realizations of a pairing -/

noncomputable section
open scoped TensorProduct

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.SchwartzBruhatProof
open HarmonicAnalysis Theta

universe u w t

namespace RationalWeil

variable {F : Type u} [Field F] {E : Type t} [AddCommGroup E] [Module F E]
  {ι : Type*} [Fintype ι]

private theorem diagonal (b : Module.Basis ι F E) (C : LinearMap.BilinForm F E)
    (hb : C.IsOrthoᵢ b) (x : E) :
    C x x = ∑ i, C (b i) (b i) * (b.equivFun x i) ^ 2 := by
  classical
  obtain ⟨z, rfl⟩ := b.equivFun.symm.surjective x
  rw [LinearEquiv.apply_symm_apply, Module.Basis.equivFun_symm_apply, map_sum C, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  · intro j _ hji
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.isOrthoᵢ_def.mp hb i j hji.symm, mul_zero]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace E] [IsModuleTopology F E]

private theorem transport (b : Module.Basis ι F E) (C : LinearMap.BilinForm F E)
    (hb : C.IsOrthoᵢ b) (χ : UnitaryAdditiveCharacter F)
    (q : (ι → F) → ℂ) (hq : IsCharacterOfSecondDegree q)
    (he : ∀ z, q z = χ.complex ((∑ i, C (b i) (b i) * z i ^ 2) / 2)) :
    let f := fun x => χ.complex (C x x / 2)
    IsCharacterOfSecondDegree f ∧ weilIndex f = weilIndex q := by
  let _ := IsModuleTopology.isTopologicalAddGroup F E
  let _ : IsFiniteDimensionalOverLocalField F E := ⟨Module.Finite.of_basis b, inferInstance⟩
  let T : E ≃ₜ+ (ι → F) :=
    { b.equivFun.toAddEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  have h : (fun x => χ.complex (C x x / 2)) = fun x => q (T x) := by
    funext x
    rw [he, diagonal b C hb]
    rfl
  dsimp only
  rw [h]
  exact ⟨hq.comp_addEquiv T, weilIndex_comp_addEquiv hq T⟩

end RationalWeil

/-- One rational orthogonal basis computes the constants on all local models. -/
theorem rationalWeil : RationalWeilStatement.{u,w,t} := by
  intro k _ _ _ ψ hψ V _ _ _ B hB hnd
  let _ : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) ⟨hB.eq⟩
  let d := fun i => B (b i) (b i)
  have hd : ∀ i, d i ≠ 0 := hb.not_isOrtho_basis_self_of_separatingLeft hnd.1
  obtain ⟨hq, hS⟩ := weilProduct ψ hψ d hd
  refine ⟨b, hb, ?_⟩
  let c := fun v => ∏ i, weilIndex (fun x : FiniteCompletion k v =>
    (localComponent ψ hψ v).complex (algebraMap k (FiniteCompletion k v) (d i) * x ^ 2 / 2))
  have hc : c = fun v => weilIndex (diagonalPhase ψ d v) :=
    funext fun v => (hq v).2.symm
  change (∀ v, ‖c v‖ = 1) ∧ _ ∧ ∃ S : Finset (FinitePlace k),
    (∀ v ∉ S, c v = 1) ∧ ∀ T : Finset (FinitePlace k), S ⊆ T → ∏ v ∈ T, c v = 1
  refine ⟨fun v => ?_, ?_, by rw [hc]; exact hS⟩
  · let _ : ValuativeRel (FiniteCompletion k v) := (CompletionPadic.topologicalData v).valuativeRel
    let _ : IsNonarchimedeanLocalField (FiniteCompletion k v) :=
      (CompletionPadic.topologicalData v).localField
    rw [hc]
    exact norm_weilIndex (hq v).1
  · intro v E _ _ _ _ e C hC
    let _ : ValuativeRel (FiniteCompletion k v) := (CompletionPadic.topologicalData v).valuativeRel
    let _ : IsNonarchimedeanLocalField (FiniteCompletion k v) :=
      (CompletionPadic.topologicalData v).localField
    let a := (b.baseChange (FiniteCompletion k v)).map e
    have ha (i j) : C (a i) (a j) = algebraMap k (FiniteCompletion k v) (B (b i) (b j)) := by
      simp only [a, Module.Basis.map_apply, Module.Basis.baseChange_apply, hC]
    have ho : C.IsOrthoᵢ a := by
      refine LinearMap.isOrthoᵢ_def.mpr fun i j hij => ?_
      rw [ha, LinearMap.isOrthoᵢ_def.mp hb i j hij, map_zero]
    have he (z) : diagonalPhase ψ d v z =
        (localComponent ψ hψ v).complex ((∑ i, C (a i) (a i) * z i ^ 2) / 2) := by
      simp only [ha]
      rfl
    obtain ⟨h, h'⟩ := RationalWeil.transport a C ho _ _ (hq v).1 he
    exact ⟨h, h'.trans (hq v).2⟩

end Langlands.Endoscopy.LieGlobal
