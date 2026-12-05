import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Inserting a two-factor tensor into two slots of a finite tensor

Fix vectors `w i` in a family of modules `V i` and two distinct indices `a ≠ b`. Given linear
maps `e₀ : W 0 → V a` and `e₁ : W 1 → V b`, the map `pairSlotMap` sends a pure tensor
`v 0 ⊗ v 1` of the two-factor tensor product of the `W i` to the pure tensor whose entries are
`e₀ (v 0)` in slot `a`, `e₁ (v 1)` in slot `b`, and `w i` in every other slot. It intertwines
operators acting factorwise in the two slots with factorwise operators fixing the frozen vectors.
-/

noncomputable section

namespace Langlands.FiniteTensor

open PiTensorProduct
open scoped TensorProduct

universe uR uI uV uW

variable {R : Type uR} [CommSemiring R] {ι : Type uI} [DecidableEq ι] {V : ι → Type uV}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  {W : Fin 2 → Type uW} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  (w : ∀ i, V i) {a b : ι} (hab : a ≠ b) (e₀ : W 0 →ₗ[R] V a) (e₁ : W 1 →ₗ[R] V b)

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- The multilinear map inserting `e₀ (v 0)` in slot `a` and `e₁ (v 1)` in slot `b` of the
pure tensor of the vectors `w i`. -/
def pairSlotMultilinear : MultilinearMap R W (⨂[R] i, V i) where
  toFun v := tprod R (Function.update (Function.update w a (e₀ (v 0))) b (e₁ (v 1)))
  map_update_add' := by
    intro _ v i x y
    rcases fin_two_cases i with rfl | rfl
    · have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
      simp only [Function.update_self, Function.update_of_ne h10, map_add]
      rw [Function.update_comm hab, Function.update_comm hab, Function.update_comm hab]
      exact (tprod R).map_update_add _ a _ _
    · have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
      simp only [Function.update_self, Function.update_of_ne h01, map_add]
      exact (tprod R).map_update_add _ b _ _
  map_update_smul' := by
    intro _ v i r x
    rcases fin_two_cases i with rfl | rfl
    · have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
      simp only [Function.update_self, Function.update_of_ne h10, map_smul]
      rw [Function.update_comm hab, Function.update_comm hab]
      exact (tprod R).map_update_smul _ a _ _
    · have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
      simp only [Function.update_self, Function.update_of_ne h01, map_smul]
      exact (tprod R).map_update_smul _ b _ _

/-- The linear map from the two-factor tensor product inserting its factors into slots `a` and
`b`, with the vectors `w i` in the other slots. -/
def pairSlotMap : (⨂[R] i, W i) →ₗ[R] (⨂[R] i, V i) :=
  lift (pairSlotMultilinear w hab e₀ e₁)

theorem pairSlotMap_tprod (v : ∀ i, W i) :
    pairSlotMap w hab e₀ e₁ (tprod R v) =
      tprod R (Function.update (Function.update w a (e₀ (v 0))) b (e₁ (v 1))) :=
  lift.tprod v

/-- If the two inserted vectors are the frozen vectors of slots `a` and `b`, the image is the
pure tensor of the frozen vectors. -/
theorem pairSlotMap_tprod_of_eq (v : ∀ i, W i) (h₀ : e₀ (v 0) = w a) (h₁ : e₁ (v 1) = w b) :
    pairSlotMap w hab e₀ e₁ (tprod R v) = tprod R w := by
  rw [pairSlotMap_tprod, h₀, h₁, Function.update_eq_self, Function.update_eq_self]

/-- Factorwise operators in the two slots are carried to factorwise operators which agree with
them through `e₀` and `e₁` and fix the frozen vectors in the other slots. -/
theorem pairSlotMap_comp (L₂ : (⨂[R] i, W i) →ₗ[R] (⨂[R] i, W i))
    (L : (⨂[R] i, V i) →ₗ[R] (⨂[R] i, V i)) (A₂ : ∀ i, W i →ₗ[R] W i) (A : ∀ i, V i →ₗ[R] V i)
    (hL₂ : ∀ v, L₂ (tprod R v) = tprod R (fun i => A₂ i (v i)))
    (hL : ∀ v, L (tprod R v) = tprod R (fun i => A i (v i)))
    (hfix : ∀ i, i ≠ a → i ≠ b → A i (w i) = w i)
    (ha : ∀ x, A a (e₀ x) = e₀ (A₂ 0 x)) (hb : ∀ x, A b (e₁ x) = e₁ (A₂ 1 x))
    (z : ⨂[R] i, W i) :
    pairSlotMap w hab e₀ e₁ (L₂ z) = L (pairSlotMap w hab e₀ e₁ z) := by
  have hcomp : (pairSlotMap w hab e₀ e₁).comp L₂ = L.comp (pairSlotMap w hab e₀ e₁) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply]
    rw [hL₂, pairSlotMap_tprod, pairSlotMap_tprod, hL]
    congr 1
    funext i
    by_cases hib : i = b
    · subst hib
      rw [Function.update_self, Function.update_self, hb]
    · by_cases hia : i = a
      · subst hia
        rw [Function.update_of_ne hib, Function.update_of_ne hib, Function.update_self,
          Function.update_self, ha]
      · rw [Function.update_of_ne hib, Function.update_of_ne hib, Function.update_of_ne hia,
          Function.update_of_ne hia, hfix i hia hib]
  exact LinearMap.congr_fun hcomp z

end Langlands.FiniteTensor
