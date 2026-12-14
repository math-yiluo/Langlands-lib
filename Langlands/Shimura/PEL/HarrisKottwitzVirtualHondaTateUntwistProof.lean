import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateUntwist
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateDescentProof

/-! # Twisting a semilinear operator by a scalar with prescribed norm -/

set_option autoImplicit false
open Langlands.BaseChange
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount


open AlgebraInvolution (changeCoefficients changeCoefficients_id changeCoefficients_comp)

private noncomputable def untwistProd {J M : Type} [Field J] [CharZero J] [Field M] [Algebra ℚ M]
    (s : J ≃ₐ[ℚ] J) (b : J ⊗[ℚ] M) (i : ℕ) :=
  ((List.range i).map fun j => changeCoefficients (s ^ j).toAlgHom b).prod

private theorem untwistProd_rotate {J M : Type} [Field J] [CharZero J] [Field M] [Algebra ℚ M]
    (s : J ≃ₐ[ℚ] J) (b : J ⊗[ℚ] M) (i : ℕ) :
    untwistProd s b (i + 1) = b * changeCoefficients s.toAlgHom (untwistProd s b i) := by
  unfold untwistProd
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, pow_zero, map_list_prod,
    List.map_map, List.map_map]
  congr 1
  · exact DFunLike.congr_fun (changeCoefficients_id (R := ℚ) (A := M) (S := J)) b
  · congr 2
    funext j
    simp only [Function.comp_apply, ← AlgHom.comp_apply, ← changeCoefficients_comp, pow_succ']
    rfl

theorem virtualNormDescent {L J V C M : Type} [Field L] [CharZero L] [Field J] [CharZero J]
    [Algebra L J] [AddCommGroup V] [Module J V] [Module L V] [IsScalarTower L J V]
    [FiniteDimensional J V] [Ring C] [Algebra L C] [Field M] [Algebra ℚ M]
    (σ : J ≃ₐ[L] J) (r : ℕ) (D : AddMonoid.End V) (F : C →ₐ[L] Module.End J V)
    (A : J ⊗[ℚ] M →ₐ[J] Module.End J V) (g : M) : VirtualNormDescentStatement σ r D F A g := by
  intro h semi per du inj dc central norm
  obtain ⟨b, hb⟩ := norm
  let s := σ.restrictScalars ℚ
  have eval (a : J) (m : M) : A (a ⊗ₜ[ℚ] m) = a • A (1 ⊗ₜ[ℚ] m) := by
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have move (t : J ⊗[ℚ] M) (x : V) : D (A t x) =
      A (AlgebraInvolution.changeCoefficients s.toAlgHom t) (D x) := by
    induction t using TensorProduct.inductionOn with
    | add z w hz hw => simp [hz, hw]
    | tmul a m =>
      rw [AlgebraInvolution.changeCoefficients_tmul]
      change D (A (a ⊗ₜ[ℚ] m) x) = A (σ a ⊗ₜ[ℚ] m) (D x)
      rw [eval, eval (σ a), LinearMap.smul_apply, LinearMap.smul_apply]
      rw [semi, du]
  have commute (c : C) (t : J ⊗[ℚ] M) (x : V) : A t (F c x) = F c (A t x) := by
    induction t using TensorProduct.inductionOn with
    | add z w hz hw => simp [hz, hw]
    | tmul a m =>
      rw [eval, LinearMap.smul_apply, LinearMap.smul_apply]
      rw [map_smul]
      exact congrArg (a • ·) (LinearMap.congr_fun (central c m).symm x)
  let T : AddMonoid.End V := (A b).toAddMonoidHom.comp D
  have power (i : ℕ) (x : V) : (T ^ i) x = A (untwistProd s b i) ((D ^ i) x) := by
    induction i with
    | zero => simp [untwistProd]
    | succ i ih =>
      rw [pow_succ' T, pow_succ' D, untwistProd_rotate, map_mul]
      change A b (D ((T ^ i) x)) = A b (A _ (D ((D ^ i) x)))
      rw [ih, move]
  have ht : T ^ r = 1 := by
    ext x
    change (T ^ r) x = x
    rw [power, show untwistProd s b r = 1 ⊗ₜ[ℚ] g from hb]
    exact per x
  have st (a : J) (x : V) : T (a • x) = σ a • T x := by
    change A b (D (a • x)) = σ a • A b (D x)
    rw [semi, map_smul]
  have ct (c : C) (x : V) : T (F c x) = F c (T x) := by
    change A b (D (F c x)) = F c (A b (D x))
    rw [dc, commute]
  obtain ⟨S, _, fd, dim, act⟩ := virtualCyclicDescent σ r T F h ht st inj ct
  exact ⟨S, fd, dim, act⟩

end Langlands.Shimura.PEL.KottwitzPointCount
