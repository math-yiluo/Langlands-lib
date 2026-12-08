import Langlands.Representation.RealReductive.InnerTypeStatement

/-! # The real Lie algebra center is fixed under inner type -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct Matrix.Norms.Operator Nat

namespace Langlands.RealReductive

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The module-topology exponential of an adjoint endomorphism is the matrix exponential
in any finite basis. -/
theorem toMatrix_expAd {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ L) (x : L) :
    LinearMap.toMatrix b b (expAd L x) =
      NormedSpace.exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x)) := by
  let E := Module.End ℂ L
  let e : E ≃ₐ[ℂ] Matrix ι ι ℂ := LinearMap.toMatrixAlgEquiv b
  let : TopologicalSpace E := moduleTopology ℂ E
  let : IsModuleTopology ℂ E := ⟨rfl⟩
  let : IsTopologicalRing E := IsModuleTopology.isTopologicalRing ℂ E
  let : ContinuousSMul ℂ E := IsModuleTopology.toContinuousSMul ℂ E
  have : T2Space E := T2Space.of_injective_continuous e.injective
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
  let D : E := LieAlgebra.ad ℂ L x
  change e (NormedSpace.exp D) = NormedSpace.exp (e D)
  apply e.symm.injective
  rw [AlgEquiv.symm_apply_apply, NormedSpace.exp_eq_tsum ℂ]
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (e D)).map
    e.symm.toLinearMap.toAddMonoidHom e.symm.toLinearMap.continuous_of_finiteDimensional
  change HasSum (fun n : ℕ => e.symm ((n !⁻¹ : ℂ) • (e D) ^ n))
    (e.symm (NormedSpace.exp (e D))) at h
  simpa only [map_smul, map_pow, AlgEquiv.symm_apply_apply] using h.tsum_eq

private theorem expAd_apply_of_ad_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {x y : L} (h : ⁅x, y⁆ = 0) : expAd L x y = y := by
  let b := Module.finBasis ℂ L
  let e := LinearMap.toMatrixAlgEquiv b
  let D : Module.End ℂ L := LieAlgebra.ad ℂ L x
  let ev : Matrix _ _ ℂ →ₗ[ℂ] (_ → ℂ) :=
    b.equivFun.toLinearMap.comp ((LinearMap.applyₗ (R := ℂ) (M := L) (M₂ := L) y).comp
      e.symm.toLinearMap)
  have hev (A : Matrix _ _ ℂ) : ev A = b.equivFun (e.symm A y) := rfl
  have hseries := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (e D)).map
    ev.toAddMonoidHom ev.continuous_of_finiteDimensional
  have he (n : ℕ) (hn : n ≠ 0) : ev ((e D) ^ n) = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hev, map_pow, AlgEquiv.symm_apply_apply, pow_succ, Module.End.mul_apply]
    change b.equivFun ((D ^ k) ⁅x, y⁆) = 0
    simp [h]
  have hs : (∑' n : ℕ, ev ((n !⁻¹ : ℂ) • (e D) ^ n)) = b.equivFun y := by
    rw [tsum_eq_single 0]
    · simp [hev]
    · intro n hn
      rw [map_smul, he n hn, smul_zero]
  have hf : ev (NormedSpace.exp (e D)) = b.equivFun y := hseries.tsum_eq.symm.trans hs
  have hm : e (expAd L x) = NormedSpace.exp (e D) := toMatrix_expAd b x
  rw [← hm, hev, AlgEquiv.symm_apply_apply] at hf
  exact b.equivFun.injective hf

private theorem innerAutomorphismGroup_fixes_lieCenter {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {y : L} (hy : y ∈ LieAlgebra.center ℂ L) :
    innerAutomorphismGroup L ≤ MulAction.stabilizer (Module.End ℂ L)ˣ y := by
  apply (Subgroup.closure_le _).mpr
  rintro a ⟨x, hx⟩
  change (a : Module.End ℂ L) y = y
  rw [hx]
  exact expAd_apply_of_ad_eq_zero ((LieModule.mem_maxTrivSubmodule ℂ L L y).mp hy x)

/-- The complex inner-type condition implies that every real adjoint automorphism
fixes the real Lie algebra center pointwise. -/
theorem innerTypeLieCenter : InnerTypeLieCenterStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR g X hX
  have hz : (1 ⊗ₜ[ℝ] X : R.complexLieAlgebra) ∈ LieAlgebra.center ℂ R.complexLieAlgebra := by
    apply (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mpr
    intro Y
    induction Y using TensorProduct.inductionOn with
    | tmul a Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul,
        (LieModule.mem_maxTrivSubmodule ℝ _ _ X).mp hX Y, TensorProduct.tmul_zero]
    | add Y Z hY hZ => rw [add_lie, hY, hZ, add_zero]
  have hfix := innerAutomorphismGroup_fixes_lieCenter hz (hR g)
  change R.complexAdjoint g (1 ⊗ₜ[ℝ] X) = 1 ⊗ₜ[ℝ] X at hfix
  rw [R.complexAdjoint_tmul] at hfix
  let re := (TensorProduct.lid ℝ R.lieAlgebra).toLinearMap.comp
    (TensorProduct.map Complex.reLm (LinearMap.id : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra))
  simpa [re, Complex.reLm] using congrArg re hfix

end Langlands.RealReductive
