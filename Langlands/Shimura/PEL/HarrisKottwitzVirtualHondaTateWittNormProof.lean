import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateWittNorm
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateWittDescentProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateOrbitProof

/-! # Correcting Frobenius by the inverse of a norm factor -/
set_option autoImplicit false
open scoped Padic TensorProduct
open Langlands.DieudonneModule
namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzLocal

local notation "W" p:max k:max => WittVector p k
local notation "QW" p:max k:max => FractionRing (WittVector p k)

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier
open AlgebraInvolution (changeCoefficients changeCoefficients_id changeCoefficients_comp)

private noncomputable def orbitProduct {J M : Type} [Field J] [CharZero J] [Field M] [Algebra ℚ M]
    (s : J ≃ₐ[ℚ] J) (b : J ⊗[ℚ] M) (i : ℕ) :=
  ((List.range i).map fun j => changeCoefficients (s ^ j).toAlgHom b).prod

private theorem orbitProduct_rotate {J M : Type} [Field J] [CharZero J] [Field M] [Algebra ℚ M]
    (s : J ≃ₐ[ℚ] J) (b : J ⊗[ℚ] M) (i : ℕ) :
    orbitProduct s b (i + 1) = b * changeCoefficients s.toAlgHom (orbitProduct s b i) := by
  unfold orbitProduct
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, pow_zero, map_list_prod,
    List.map_map, List.map_map]
  congr 1
  · exact DFunLike.congr_fun (changeCoefficients_id (R := ℚ) (A := M) (S := J)) b
  · congr 2
    funext j
    simp only [Function.comp_apply, ← AlgHom.comp_apply, ← changeCoefficients_comp, pow_succ']
    rfl

private theorem rangeProduct {R : Type} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
  rw [Fin.prod_univ_eq_prod_range]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

private theorem transportProduct {J K M : Type} [Field J] [CharZero J] [Field K] [CharZero K]
    [Field M] [Algebra ℚ M] (τ : J ≃ₐ[ℚ] J) (s : K ≃ₐ[ℚ] K) (f : J →ₐ[ℚ] K)
    {r : ℕ} (e : Equiv.Perm (Fin r)) (he : ∀ i : Fin r, ∀ x, (s ^ i.val) (f x) = f ((τ ^ (e i).val) x))
    (b : J ⊗[ℚ] M) : orbitProduct s (changeCoefficients f b) r = changeCoefficients f (orbitProduct τ b r) := by
  unfold orbitProduct
  rw [rangeProduct, rangeProduct, map_prod]
  conv_rhs => rw [← Equiv.prod_comp e]
  apply Finset.prod_congr rfl
  intro i _
  have h : (s ^ i.val).toAlgHom.comp f = f.comp (τ ^ (e i).val).toAlgHom := AlgHom.ext (he i)
  rw [← AlgHom.comp_apply, ← changeCoefficients_comp, h, changeCoefficients_comp, AlgHom.comp_apply]

private theorem factorUnit {K M : Type} [Field K] [CharZero K] [Field M] [Algebra ℚ M]
    (s : K ≃ₐ[ℚ] K) (b : K ⊗[ℚ] M) {r : ℕ} (hr : 0 < r) (hu : IsUnit (orbitProduct s b r)) :
    IsUnit b := by
  cases r with
  | zero => exact (lt_irrefl _ hr).elim
  | succ r => rw [orbitProduct_rotate] at hu; exact isUnit_of_mul_isUnit_left hu

theorem virtualWittNorm {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (k : Type) [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
    {V : Type} [AddCommGroup V] [Module (W p k) V] [Module (QW p k) V]
    [IsScalarTower (W p k) (QW p k) V] [FiniteDimensional (QW p k) V]
    {C : Type} [Ring C] [Algebra ℚ_[p] C] {M : Type} [Field M] [Algebra ℚ M]
    (D : AddMonoid.End V) (L : Submodule (W p k) V) (g : M) :
    VirtualWittNormStatement (C := C) U k D L g := by
  let K := QW p k
  let : Algebra ℚ_[p] K := (padicToWittFraction p k).toAlgebra
  let : CharZero K := Algebra.charZero_of_charZero ℚ_[p] K
  let := Algebra.restrictScalars ℚ_[p] K (Module.End K V)
  let := Module.compHom V (padicToWittFraction p k)
  let s := (WittVector.FractionRing.frobenius p k).toRatAlgEquiv
  intro F A hd fg span per semi du inj dc central hg norm
  obtain ⟨b₀, hb₀⟩ := norm
  obtain ⟨f, e, he⟩ := virtualWittOrbit U k
  let b := changeCoefficients (f.restrictScalars ℚ) b₀
  have hb : orbitProduct s b r = 1 ⊗ₜ[ℚ] g := by
    have horb (i : Fin r) (x : U.field.Carrier) : (s ^ i.val) (f x) =
        f (((U.frobenius.restrictScalars ℚ) ^ (e i).val) x) := by
      rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow]
      have h := he i x
      rw [AlgEquiv.coe_pow] at h
      exact h
    unfold b
    rw [transportProduct (U.frobenius.restrictScalars ℚ) s
      (f.restrictScalars ℚ) e horb b₀, show orbitProduct (U.frobenius.restrictScalars ℚ) b₀ r = _ from hb₀,
      AlgebraInvolution.changeCoefficients_tmul, map_one]
  have hu : IsUnit (1 ⊗ₜ[ℚ] g : K ⊗[ℚ] M) :=
    (isUnit_iff_ne_zero.mpr hg).map (Algebra.TensorProduct.includeRight (A := K) (R := ℚ))
  obtain ⟨u, hu'⟩ := factorUnit s b U.cyclic.pos (hb.symm ▸ hu)
  let t : K ⊗[ℚ] M := ↑u⁻¹
  have hbt : b * t = 1 := by rw [← hu']; exact Units.mul_inv _
  have eval (a : K) (m : M) : A (a ⊗ₜ[ℚ] m) = a • A (1 ⊗ₜ[ℚ] m) := by
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have move (t : K ⊗[ℚ] M) (x : V) : D (A t x) =
      A (AlgebraInvolution.changeCoefficients s.toAlgHom t) (D x) := by
    induction t using TensorProduct.inductionOn with
    | add z w hz hw => simp [hz, hw]
    | tmul a m =>
      rw [AlgebraInvolution.changeCoefficients_tmul]
      change D (A (a ⊗ₜ[ℚ] m) x) = A (s a ⊗ₜ[ℚ] m) (D x)
      rw [eval, eval (s a), LinearMap.smul_apply, LinearMap.smul_apply]
      rw [semi, du]
      rfl
  have commute (c : C) (t : K ⊗[ℚ] M) (x : V) : A t (F c x) = F c (A t x) := by
    induction t using TensorProduct.inductionOn with
    | add z w hz hw => simp [hz, hw]
    | tmul a m =>
      rw [eval, LinearMap.smul_apply, LinearMap.smul_apply]
      rw [map_smul]
      exact congrArg (a • ·) (LinearMap.congr_fun (central c m).symm x)
  let T : AddMonoid.End V := (A t).toAddMonoidHom.comp D
  have cancel (x : V) : A b (T x) = D x := by
    change (A b * A t) (D x) = D x
    rw [← map_mul, hbt, map_one, Module.End.one_apply]
  have power (i : ℕ) (x : V) : D^[i] x = A (orbitProduct s b i) (T^[i] x) := by
    induction i with
    | zero => simp [orbitProduct]
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, move, orbitProduct_rotate,
        mul_comm b, map_mul, Module.End.mul_apply, cancel]
  have hp : T^[r] '' (L : Set V) = L := by
    have hi : Function.Injective (A (1 ⊗ₜ[ℚ] g)) := by
      intro x y h
      apply_fun A (1 ⊗ₜ[ℚ] g⁻¹) at h
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, inv_mul_cancel₀ hg, ← Algebra.TensorProduct.one_def, map_one] at h
      exact h
    apply Set.image_injective.mpr hi
    rw [Set.image_image, ← per]
    congr 1
    funext x
    rw [power, hb]
  have ht : Function.Injective T := fun x y h => hd (by rw [← cancel, ← cancel y, h])
  have st (a : K) (x : V) : T (a • x) = s a • T x := by
    change A t (D (a • x)) = s a • A t (D x)
    rw [semi, map_smul]
    rfl
  have ct (c : C) (x : V) : T (F c x) = F c (T x) := by
    change A t (D (F c x)) = F c (A t (D x))
    rw [dc, commute]
  obtain ⟨S, _, fd, dim, act⟩ := virtualWittDescent p k T L r F U.cyclic.pos ht fg span hp st inj ct
  exact ⟨S, fd, dim, act⟩

end Langlands.Shimura.PEL.KottwitzPointCount
