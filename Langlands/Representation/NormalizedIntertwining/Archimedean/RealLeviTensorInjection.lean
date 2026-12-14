import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Combining two injections into tensor products -/
set_option autoImplicit false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open scoped TensorProduct

variable {V W E H V' W' X X' F : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
  [AddCommGroup F] [Module ℂ F]
  (e : X ≃ₗ[ℂ] V ⊗[ℂ] W) (e' : X' ≃ₗ[ℂ] V' ⊗[ℂ] W')
  (i : V' →ₗ[ℂ] V ⊗[ℂ] E) (j : W' →ₗ[ℂ] W ⊗[ℂ] H) (k : E ⊗[ℂ] H →ₗ[ℂ] F)

/-- The diagonal infinitesimal action of two operators. -/
def leviTensorSum (A : Module.End ℂ V) (B : Module.End ℂ W) : Module.End ℂ (V ⊗[ℂ] W) :=
  LinearMap.rTensor W A + LinearMap.lTensor V B

theorem leviTensorSum_tmul (A : Module.End ℂ V) (B : Module.End ℂ W) (v : V) (w : W) :
    leviTensorSum A B (v ⊗ₜ[ℂ] w) = A v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] B w := rfl

private def attachCoefficients :
    (V ⊗[ℂ] E) ⊗[ℂ] (W ⊗[ℂ] H) →ₗ[ℂ] X ⊗[ℂ] F :=
  (TensorProduct.map e.symm.toLinearMap k).comp
    (TensorProduct.tensorTensorTensorComm ℂ V E W H).toLinearMap

local notation "f" => attachCoefficients e k

private theorem attachCoefficients_tmul (v : V) (u : E) (w : W) (t : H) :
    f ((v ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] t)) = e.symm (v ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] k (u ⊗ₜ[ℂ] t) := rfl

/-- Apply the two block injections, then collect the finite coefficients in `F`. -/
def realLeviTensorInjection : X' →ₗ[ℂ] X ⊗[ℂ] F :=
  (f).comp ((TensorProduct.map i j).comp e'.toLinearMap)

local notation "J" => realLeviTensorInjection e e' i j k

theorem realLeviTensorInjection_injective (hi : Function.Injective i) (hj : Function.Injective j)
    (hk : Function.Injective k) : Function.Injective J := by
  have h₁ := TensorProduct.map_injective_of_flat_flat i j hi hj
  have h₂ := TensorProduct.map_injective_of_flat_flat e.symm.toLinearMap k e.symm.injective hk
  exact (h₂.comp (TensorProduct.tensorTensorTensorComm ℂ V E W H).injective).comp
    (h₁.comp e'.injective)

theorem realLeviTensorInjection_degree (D : Module.End ℂ F) (hd : ∀ y, D (k y) = 0) (x : X') :
    LinearMap.lTensor X D (J x) = 0 := by
  suffices ∀ z, LinearMap.lTensor X D (TensorProduct.map e.symm.toLinearMap k z) = 0 from this _
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul v w => rw [TensorProduct.map_tmul, LinearMap.lTensor_tmul, hd, TensorProduct.tmul_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]

variable (A : Module.End ℂ V) (B : Module.End ℂ W) (C : Module.End ℂ E) (D : Module.End ℂ H)
  (A' : Module.End ℂ V') (B' : Module.End ℂ W')
  (S : Module.End ℂ X) (S' : Module.End ℂ X') (R : Module.End ℂ F)

theorem realLeviTensorInjection_compact
    (hs : ∀ x, e (S x) = TensorProduct.map A B (e x))
    (hs' : ∀ x, e' (S' x) = TensorProduct.map A' B' (e' x))
    (hi : ∀ v, i (A' v) = TensorProduct.map A C (i v))
    (hj : ∀ w, j (B' w) = TensorProduct.map B D (j w))
    (hk : ∀ y, k (TensorProduct.map C D y) = R (k y)) (x : X') :
    J (S' x) = TensorProduct.map S R (J x) := by
  have h (u : V ⊗[ℂ] E) (t : W ⊗[ℂ] H) :
      f (TensorProduct.map A C u ⊗ₜ[ℂ] TensorProduct.map B D t) =
        TensorProduct.map S R (f (u ⊗ₜ[ℂ] t)) := by
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | tmul a b =>
      induction t using TensorProduct.inductionOn with
      | add c d hc hd => simp only [map_add, TensorProduct.tmul_add, hc, hd]
      | tmul c d =>
        have ht (y) : S (e.symm y) = e.symm (TensorProduct.map A B y) := by
          apply e.injective
          rw [hs, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, attachCoefficients_tmul,
          attachCoefficients_tmul, TensorProduct.map_tmul, ht, ← hk,
          TensorProduct.map_tmul, TensorProduct.map_tmul]
  simp only [realLeviTensorInjection, LinearMap.comp_apply, LinearEquiv.coe_coe, hs']
  generalize e' x = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp only [TensorProduct.map_tmul, hi, hj, h]

/-- The two factor maps and the coefficient inclusion transport the Lie action,
including a common scalar normalization on both Levi products. -/
def RealLeviTensorInjectionStatement (z : ℂ) : Prop :=
  (∀ x, e (S x) = z • e x + leviTensorSum A B (e x)) →
  (∀ x, e' (S' x) = z • e' x + leviTensorSum A' B' (e' x)) →
  (∀ v, i (A' v) = leviTensorSum A C (i v)) →
  (∀ w, j (B' w) = leviTensorSum B D (j w)) →
  (∀ y, k (leviTensorSum C D y) = R (k y)) → ∀ x, J (S' x) = leviTensorSum S R (J x)

theorem realLeviTensorInjection_lie (z : ℂ) :
    RealLeviTensorInjectionStatement e e' i j k A B C D A' B' S S' R z := by
  intro hs hs' hi hj hk x
  have h (u : V ⊗[ℂ] E) (t : W ⊗[ℂ] H) :
      z • f (u ⊗ₜ[ℂ] t) + (f (leviTensorSum A C u ⊗ₜ[ℂ] t) + f (u ⊗ₜ[ℂ] leviTensorSum B D t)) =
        leviTensorSum S R (f (u ⊗ₜ[ℂ] t)) := by
    induction u using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [map_add, TensorProduct.add_tmul, smul_add, ← ha, ← hb]
      abel
    | tmul a b =>
      induction t using TensorProduct.inductionOn with
      | add c d hc hd =>
        simp only [map_add, TensorProduct.tmul_add, smul_add, ← hc, ← hd]
        abel
      | tmul c d =>
        have ht (y) : S (e.symm y) = z • e.symm y + e.symm (leviTensorSum A B y) := by
          apply e.injective
          rw [hs, map_add, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        simp only [leviTensorSum_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
          attachCoefficients_tmul, ht, ← hk, TensorProduct.smul_tmul']
        abel
  simp only [realLeviTensorInjection, LinearMap.comp_apply, LinearEquiv.coe_coe, hs']
  generalize e' x = y
  induction y using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add (leviTensorSum A' B'), smul_add, add_add_add_comm]
    rw [map_add, map_add, ha, hb, map_add, map_add, map_add]
  | tmul a b =>
    simp only [leviTensorSum_tmul, map_add, map_smul, TensorProduct.map_tmul, hi, hj, h]

#check RealLeviTensorInjectionStatement
end Langlands.NormalizedIntertwining.Archimedean
