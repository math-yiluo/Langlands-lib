import Langlands.Ngo.DeltaCodimension.Cartan

/-! # The contragredient Weyl action in Cartan coordinates -/

set_option autoImplicit false

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation
open scoped Matrix TensorProduct

/-- The conductor, integral matrix and root evaluations of the split Cartan action. -/
theorem cartanAction : CartanActionStatement := by
  intro k ι X Y _ _ _ P n B w
  let ρ : P.weylGroup →* Module.End ℤ X :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (Local.characterAction P)
  refine ⟨?_, ⟨(LinearMap.toMatrix B B (ρ w⁻¹))ᵀ, ?_, ?_⟩, ?_⟩
  · have hfix : weightSpace (Local.lieAction k P w) 1 0 =
        LinearMap.fixedSubmodule (Local.lieAction k P w).toLinearMap := by
      rw [weightSpace, pow_zero, one_smul, LinearMap.fixedSubmodule_eq_ker]
    rw [conductor, Local.generatorConductor, hfix]
  · rw [← Matrix.transpose_pow, LinearMap.toMatrix_pow, ← map_pow, inv_pow,
      pow_orderOf_eq_one, inv_one, map_one, LinearMap.toMatrix_one, Matrix.transpose_one]
  · ext i j
    rw [LinearMap.toMatrix_apply, cartanBasis, Basis.dualBasis_repr, LinearEquiv.coe_coe,
      Basis.baseChange_apply, Local.lieAction_apply, Basis.dualBasis_apply,
      Basis.baseChange_repr_tmul, Matrix.map_apply, Matrix.transpose_apply,
      LinearMap.toMatrix_apply, zsmul_eq_mul, mul_one]
    rfl
  · intro v i
    change Local.lieAction k P w v (1 ⊗ₜ[ℤ] P.root i) =
      v (1 ⊗ₜ[ℤ] P.root (P.weylGroupToPerm w⁻¹ i))
    rw [Local.lieAction_apply, P.weylGroup_apply_root]

end Langlands.Ngo.DeltaCodimension
