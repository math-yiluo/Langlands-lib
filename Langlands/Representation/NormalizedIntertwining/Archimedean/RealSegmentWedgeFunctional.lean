import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentHighestWedge
import Mathlib.LinearAlgebra.Contraction

/-! # Upper triangular eigenfunctionals after translation by a dual exterior power -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.HighestStep
open scoped TensorProduct
open Module (Dual)

variable {n r : ℕ} {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  (E : Fin n → Fin n → Module.End ℂ W) (F : Fin n → Fin n → Module.End ℂ V)

/-- Contragredient action on the full linear dual. -/
def dualAction (a b : Fin n) : Module.End ℂ (Dual ℂ W) := -(E a b).dualMap

/-- Add a scalar multiple of the trace to the infinitesimal action. -/
def traceShift (c : ℂ) (a b : Fin n) : Module.End ℂ W :=
  E a b + if a = b then c • LinearMap.id else 0

/-- The upper unipotent Lie algebra acts trivially on the functional, and the
specified diagonal eigenvalues include the half sum of positive roots. -/
def HasFunctional (β : Fin n → ℂ) : Prop :=
  ∃ p : Dual ℂ W, p ≠ 0 ∧ (∀ a w, p (E a a w) = β a * p w) ∧
    ∀ a b, a < b → ∀ w, p (E a b w) = 0

@[simp] theorem dualAction_apply (a b : Fin n) (p : Dual ℂ W) (w : W) :
    dualAction E a b p w = -p (E a b w) := rfl

variable {E F} {β : Fin n → ℂ}

theorem MatrixAction.dual (h : MatrixAction E) : MatrixAction (dualAction E) := by
  intro a b i j p
  apply LinearMap.ext
  intro w
  simp only [LinearMap.sub_apply,LinearMap.add_apply,dualAction_apply,neg_neg]
  rw [h a b i j w,map_sub,map_add]
  split_ifs <;> simp only [map_zero,LinearMap.zero_apply,dualAction_apply] <;> abel

theorem hasFunctional_iff : HasFunctional E β ↔
    ∃ p : Dual ℂ W, p ≠ 0 ∧ Highest (dualAction E) (-β) p := by
  simp only [HasFunctional,Highest,LinearMap.ext_iff,dualAction_apply,LinearMap.smul_apply,
    Pi.neg_apply,smul_eq_mul,neg_mul,neg_inj,LinearMap.zero_apply,neg_eq_zero]

/-- Pair the two tensor products by evaluation in each argument. -/
def pairTensor (W V : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V] :
    Dual ℂ W ⊗[ℂ] V →ₗ[ℂ] Dual ℂ (W ⊗[ℂ] Dual ℂ V) :=
  (TensorProduct.dualDistrib ℂ W (Dual ℂ V)).comp ((Dual.eval ℂ V).lTensor (Dual ℂ W))

theorem pairTensor_tmul (p : Dual ℂ W) (v : V) (w : W) (q : Dual ℂ V) :
    pairTensor W V (p ⊗ₜ[ℂ] v) (w ⊗ₜ[ℂ] q) = p w * q v := rfl

theorem pairTensor_eval (t : Dual ℂ W ⊗[ℂ] V) (w : W) (q : Dual ℂ V) :
    pairTensor W V t (w ⊗ₜ[ℂ] q) = q (dualTensorHom ℂ W V t w) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | tmul p v => rw [pairTensor_tmul,dualTensorHom_apply,map_smul,smul_eq_mul]

theorem pairTensor_ne_zero [Module.Finite ℂ V] {t : Dual ℂ W ⊗[ℂ] V} (ht : t ≠ 0) :
    pairTensor W V t ≠ 0 := by
  intro h
  apply ht
  apply dualTensorHom_bijective_of_finite_projective_right (R := ℂ) (M := W) (N := V) |>.injective
  rw [map_zero]
  apply LinearMap.ext
  intro w
  rw [LinearMap.zero_apply,← Module.eval_apply_eq_zero_iff ℂ]
  apply LinearMap.ext
  intro q
  rw [Dual.eval_apply,← pairTensor_eval,h,LinearMap.zero_apply,LinearMap.zero_apply]

theorem pairTensor_intertwines (E : Fin n → Fin n → Module.End ℂ W)
    (F : Fin n → Fin n → Module.End ℂ V) (a b : Fin n) (t : Dual ℂ W ⊗[ℂ] V) :
    pairTensor W V (tensorAction (dualAction E) F a b t) =
      dualAction (tensorAction E (dualAction F)) a b (pairTensor W V t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul p v =>
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul w q =>
      simp only [dualAction_apply,tensorAction_tmul,map_add,LinearMap.add_apply,pairTensor_tmul]
      ring

theorem HasFunctional.traceShift_tensor (h : HasFunctional (tensorAction E F) β) (c : ℂ) :
    HasFunctional (tensorAction E (traceShift F c)) (fun a => β a + c) := by
  obtain ⟨p,hp,hd,hu⟩ := h
  refine ⟨p,hp,?_,?_⟩
  · intro a t
    have he : tensorAction E (traceShift F c) a a t = tensorAction E F a a t + c • t := by
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add,hx,hy,map_add,smul_add]; abel
      | tmul w v =>
        simp only [tensorAction_tmul,traceShift,↓reduceIte,LinearMap.add_apply,
          LinearMap.smul_apply,LinearMap.id_apply,TensorProduct.tmul_add,
          TensorProduct.tmul_smul,add_assoc]
    rw [he,map_add,map_smul,hd,smul_eq_mul,add_mul]
  · intro a b hab t
    simpa only [tensorAction,traceShift,ite_eq_right hab.ne,add_zero] using hu a b hab t

theorem functional_of_tensor_highest [Module.Finite ℂ V]
    {t : Dual ℂ W ⊗[ℂ] V} (ht : t ≠ 0)
    (hh : Highest (tensorAction (dualAction E) F) β t) :
    HasFunctional (tensorAction E (dualAction F)) (-β) := by
  rw [hasFunctional_iff,neg_neg]
  refine ⟨pairTensor W V t,pairTensor_ne_zero ht,?_,?_⟩
  · intro a
    rw [← pairTensor_intertwines,hh.1,map_smul]
  · intro a b hab
    rw [← pairTensor_intertwines,hh.2 a b hab,map_zero]

/-- Dual exterior power with a possible scalar trace twist. -/
def shiftedWedge (n r : ℕ) (c : ℂ) : Fin n → Fin n → Module.End ℂ (Dual ℂ (Wedge n r)) :=
  traceShift (dualAction (wedgeAction n r)) c

/-- Translation of an upper triangular eigenfunctional, allowing the first factor to
be infinite dimensional. -/
def RealSegmentWedgeFunctional : Prop :=
  ∀ (n r : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W]
    (E : Fin n → Fin n → Module.End ℂ W) (β : Fin n → ℂ) (f : Fin r → Fin n) (c : ℂ),
    MatrixAction E → HasFunctional E β → StrictAnti f → Admissible (-β) f →
    HasFunctional (tensorAction E (shiftedWedge n r c))
      (fun a => β a - (if ∃ j, f j = a then 1 else 0) + c)

theorem realSegmentWedgeFunctional : RealSegmentWedgeFunctional := by
  intro n r W _ _ E β f c he h hf hd
  obtain ⟨p,hp,hh⟩ := hasFunctional_iff.mp h
  obtain ⟨t,ht,hh'⟩ := realSegmentHighestWedge n r _ _ _ p f he.dual hh hp hf hd
  have heq : -marked (-β) f = fun a => β a - (if ∃ j, f j = a then 1 else 0) := by
    funext a
    simp only [Pi.neg_apply,marked]
    abel
  have ht' := functional_of_tensor_highest ht hh'
  rw [heq] at ht'
  exact ht'.traceShift_tensor c

#check RealSegmentWedgeFunctional
end Langlands.NormalizedIntertwining.Archimedean.HighestStep
