import Langlands.Algebra.EnvelopingTensorSection
import Mathlib.Algebra.Algebra.Bilinear

/-! # Insertion coefficients for ordered words -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open MulOpposite

namespace Langlands.Algebra.UniversalEnveloping

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L]
  {E F : Type*} [Ring E] [Algebra k E] [Ring F] [Algebra k F]

local notation "T" => TensorAlgebra k L
local notation "ιT" => TensorAlgebra.ι k (M := L)
local notation "State" => ((L ⊗[k] E) × F)

private theorem intertwine_tensorHom {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (f : M →ₗ[k] N)
    (P : T →ₐ[k] Module.End k M) (Q : T →ₐ[k] Module.End k N)
    (hgen : ∀ x v, f (P (ιT x) v) = Q (ιT x) (f v)) (t : T) (v : M) :
    f (P t v) = Q t (f v) := by
  have h : f.comp ((LinearMap.applyₗ v).comp P.toLinearMap) =
      (LinearMap.applyₗ (f v)).comp Q.toLinearMap := by
    apply tensor_linearMap_ext k L
    intro l
    change f (P (tensorWord k L l) v) = Q (tensorWord k L l) (f v)
    induction l with
    | nil => simp
    | cons x l ih => simp only [tensorWord_cons, map_mul, Module.End.mul_apply, hgen, ih]
  exact LinearMap.congr_fun h t

private def insertionStep (A : L →ₗ[k] E) (B : L →ₗ[k] F) (e : F →ₐ[k] E) :
    L →ₗ[k] Module.End k State where
  toFun x :=
    ((((LinearMap.mulLeft k (A x)).lTensor L).comp (LinearMap.fst k (L ⊗[k] E) F)) +
      (((TensorProduct.mk k L E x).comp e.toLinearMap).comp (LinearMap.snd k (L ⊗[k] E) F))).prod
        ((LinearMap.mulRight k (B x)).comp (LinearMap.snd k (L ⊗[k] E) F))
  map_add' x y := by
    apply LinearMap.ext
    rintro ⟨s, r⟩
    apply Prod.ext
    · have h : (LinearMap.mulLeft k (A (x + y))) =
          LinearMap.mulLeft k (A x) + LinearMap.mulLeft k (A y) := by
        ext a
        simp [map_add, add_mul]
      change (LinearMap.mulLeft k (A (x + y))).lTensor L s + (x + y) ⊗ₜ[k] e r =
        ((LinearMap.mulLeft k (A x)).lTensor L s + x ⊗ₜ[k] e r) +
          ((LinearMap.mulLeft k (A y)).lTensor L s + y ⊗ₜ[k] e r)
      rw [h, LinearMap.lTensor_add, LinearMap.add_apply, TensorProduct.add_tmul]
      abel
    · simp [LinearMap.mulRight_apply, mul_add]
  map_smul' c x := by
    apply LinearMap.ext
    rintro ⟨s, r⟩
    apply Prod.ext
    · have h : LinearMap.mulLeft k (A (c • x)) = c • LinearMap.mulLeft k (A x) := by
        ext a
        simp
      change (LinearMap.mulLeft k (A (c • x))).lTensor L s + (c • x) ⊗ₜ[k] e r =
        c • ((LinearMap.mulLeft k (A x)).lTensor L s + x ⊗ₜ[k] e r)
      rw [h, LinearMap.lTensor_smul, LinearMap.smul_apply, smul_add, TensorProduct.smul_tmul']
    · simp [LinearMap.mulRight_apply]

private def insertionLift (A : L →ₗ[k] E) (B : L →ₗ[k] F) (e : F →ₐ[k] E) :
    T →ₐ[k] Module.End k State :=
  TensorAlgebra.lift k (insertionStep A B e)

private theorem insertionLift_ι (A : L →ₗ[k] E) (B : L →ₗ[k] F) (e : F →ₐ[k] E)
    (x : L) (s : State) :
    insertionLift A B e (ιT x) s =
      ((LinearMap.mulLeft k (A x)).lTensor L s.1 + x ⊗ₜ[k] e s.2, s.2 * B x) := by
  rw [insertionLift, TensorAlgebra.lift_ι_apply]
  rfl

/-- Sum of the coefficients obtained by removing one letter from an ordered word, acting by
`A` on its prefix and by `B` in reverse order on its suffix, the latter mapped by `e`. -/
def insertionTensor (A : L →ₗ[k] E) (B : L →ₗ[k] F) (e : F →ₐ[k] E) : T →ₗ[k] L ⊗[k] E :=
  (LinearMap.fst k (L ⊗[k] E) F).comp
    ((LinearMap.applyₗ ((0, 1) : State)).comp (insertionLift A B e).toLinearMap)

/-- Evaluation of an insertion coefficient at a given linear action. -/
def insertionEvaluation (D : L →ₗ[k] E) : L ⊗[k] E →ₗ[k] E :=
  TensorProduct.lift <| LinearMap.mk₂ k (fun x a => a * D x)
    (fun x y a => by simp [mul_add]) (fun r x a => by simp)
    (fun x a b => by simp [add_mul]) (fun r x a => by simp)

@[simp] theorem insertionEvaluation_tmul (D : L →ₗ[k] E) (x : L) (a : E) :
    insertionEvaluation D (x ⊗ₜ[k] a) = a * D x := rfl

private theorem insertionEvaluation_mulLeft (D : L →ₗ[k] E) (a : E) (s : L ⊗[k] E) :
    insertionEvaluation D ((LinearMap.mulLeft k a).lTensor L s) =
      a * insertionEvaluation D s := by
  induction s using TensorProduct.inductionOn with
  | tmul x b => simp [mul_assoc]
  | add s t hs ht => simp [hs, ht, mul_add]

private def rightMultiplication : Fᵐᵒᵖ →ₐ[k] Module.End k F where
  toFun a := LinearMap.mulRight k a.unop
  map_one' := by ext x; change x * 1 = x; rw [mul_one]
  map_mul' a b := by ext x; change x * (b.unop * a.unop) = x * b.unop * a.unop; rw [mul_assoc]
  map_zero' := by ext x; change x * 0 = 0; rw [mul_zero]
  map_add' a b := by ext x; change x * (a.unop + b.unop) = x * a.unop + x * b.unop; rw [mul_add]
  commutes' r := by
    ext x
    change x * algebraMap k F r = r • x
    rw [← Algebra.commutes r x, Algebra.smul_def]

/-- Inserting the difference of the two generator actions telescopes to the difference of the
ordered left action and the reverse ordered right action. -/
theorem insertionEvaluation_insertionTensor
    (A : T →ₐ[k] E) (B : T →ₐ[k] Fᵐᵒᵖ) (e : F →ₐ[k] E)
    (hcomm : ∀ x : L, ∀ b : F, Commute (A (ιT x)) (e b)) (t : T) :
    let a := A.toLinearMap.comp ιT
    let b := ((opLinearEquiv k).symm.toLinearMap.comp B.toLinearMap).comp ιT
    insertionEvaluation (a - e.toLinearMap.comp b) (insertionTensor a b e t) =
      A t - e ((B t).unop) := by
  dsimp only
  let a := A.toLinearMap.comp ιT
  let b := ((opLinearEquiv k).symm.toLinearMap.comp B.toLinearMap).comp ιT
  let D := a - e.toLinearMap.comp b
  let Q := insertionLift a b e
  let p := LinearMap.fst k (L ⊗[k] E) F
  let q := LinearMap.snd k (L ⊗[k] E) F
  let s : State := (0, 1)
  let f := (insertionEvaluation D).comp p + e.toLinearMap.comp q
  have hright : (Q t s).2 = (B t).unop := by
    have h := intertwine_tensorHom q Q (rightMultiplication.comp B) (fun x v => by
      change (Q (ιT x) v).2 = v.2 * (B (ιT x)).unop
      rw [insertionLift_ι]
      rfl) t s
    change (Q t s).2 = 1 * (B t).unop at h
    simpa only [one_mul] using h
  have hleft : insertionEvaluation D (Q t s).1 + e ((Q t s).2) = A t := by
    have h := intertwine_tensorHom f Q ((Algebra.lmul k E).comp A) (fun x v => by
      change insertionEvaluation D (Q (ιT x) v).1 + e (Q (ιT x) v).2 =
        A (ιT x) * (insertionEvaluation D v.1 + e v.2)
      simp only [Q, insertionLift_ι, map_add, insertionEvaluation_tmul,
        insertionEvaluation_mulLeft, map_mul, D, LinearMap.sub_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, a, mul_sub, mul_add, add_assoc,
        sub_add_cancel, (hcomm x v.2).eq]) t s
    change insertionEvaluation D (Q t s).1 + e (Q t s).2 =
      A t * (insertionEvaluation D 0 + e 1) at h
    simpa only [map_zero, map_one, zero_add, mul_one] using h
  rw [hright] at hleft
  exact eq_sub_of_add_eq hleft

/-- The infinitesimal action on insertion coefficients is the sum of the generator derivative
and the commutator on the endomorphism factor. -/
def insertionAdjoint (δ : L →ₗ[k] L) (c : E) : L ⊗[k] E →ₗ[k] L ⊗[k] E :=
  δ.rTensor E + (LieAlgebra.ad k E c).lTensor L

@[simp] theorem insertionAdjoint_tmul (δ : L →ₗ[k] L) (c : E) (x : L) (a : E) :
    insertionAdjoint δ c (x ⊗ₜ[k] a) = δ x ⊗ₜ[k] a + x ⊗ₜ[k] ⁅c, a⁆ := rfl

private theorem commutator_mul {R : Type*} [Ring R] (a b c : R) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * c + b * ⁅a, c⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

/-- Insertion commutes with infinitesimal actions compatible with the generator evaluations. -/
theorem insertionAdjoint_insertionTensor
    (A : L →ₗ[k] E) (B : L →ₗ[k] F) (e : F →ₐ[k] E)
    (δ : L →ₗ[k] L) (c : E) (d : F)
    (hA : ∀ x, ⁅c, A x⁆ = A (δ x)) (hB : ∀ x, ⁅d, B x⁆ = B (δ x))
    (he : ∀ b, ⁅c, e b⁆ = e ⁅d, b⁆) (t : T) :
    insertionAdjoint δ c (insertionTensor A B e t) = insertionTensor A B e (tensorDerivation δ t) := by
  let Q := insertionLift A B e
  let p := LinearMap.fst k (L ⊗[k] E) F
  let q := LinearMap.snd k (L ⊗[k] E) F
  let D : Module.End k State :=
    ((insertionAdjoint δ c).comp p).prod ((LieAlgebra.ad k F d).comp q)
  have hmul (x : L) (v : L ⊗[k] E) :
      insertionAdjoint δ c ((LinearMap.mulLeft k (A x)).lTensor L v) =
        (LinearMap.mulLeft k (A x)).lTensor L (insertionAdjoint δ c v) +
          (LinearMap.mulLeft k (A (δ x))).lTensor L v := by
    induction v using TensorProduct.inductionOn with
    | tmul y a =>
      simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, insertionAdjoint_tmul, map_add,
        commutator_mul, hA, TensorProduct.tmul_add]
      abel
    | add v w hv hw => simp only [map_add, hv, hw]; abel
  have hgen : ∀ x, Q (ιT (δ x)) = ⁅D, Q (ιT x)⁆ := by
    intro x
    apply LinearMap.ext
    intro v
    change Q (ιT (δ x)) v = D (Q (ιT x) v) - Q (ιT x) (D v)
    rw [eq_sub_iff_add_eq]
    apply Prod.ext
    · change _ = insertionAdjoint δ c (Q (ιT x) v).1
      simp only [Q, insertionLift_ι, D, p, q, LinearMap.prod_apply, Function.prod,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LieAlgebra.ad_apply,
        Prod.fst_add, map_add, hmul, insertionAdjoint_tmul, he]
      abel
    · change _ = ⁅d, (Q (ιT x) v).2⁆
      simp only [Q, insertionLift_ι, D, q, LinearMap.prod_apply, Function.prod,
        LinearMap.comp_apply, LinearMap.snd_apply, LieAlgebra.ad_apply, Prod.snd_add,
        commutator_mul, hB]
      rw [add_comm]
  have h := LinearMap.congr_fun (map_tensorDerivation δ Q D hgen t) ((0, 1) : State)
  have hz : D (0, 1) = 0 := by
    apply Prod.ext
    · exact map_zero (insertionAdjoint δ c)
    · change ⁅d, (1 : F)⁆ = 0
      simp [Ring.lie_def]
  change Q (tensorDerivation δ t) (0, 1) = D (Q t (0, 1)) - Q t (D (0, 1)) at h
  rw [hz, map_zero, sub_zero] at h
  exact (congrArg Prod.fst h).symm

/-- Insertion respects a simultaneous change of generators and of the two action algebras. -/
theorem map_insertionTensor
    (A : L →ₗ[k] E) (B : L →ₗ[k] F) (e : F →ₐ[k] E)
    (f : L →ₗ[k] L) (g : E →ₐ[k] E) (h : F →ₐ[k] F)
    (hA : ∀ x, g (A x) = A (f x)) (hB : ∀ x, h (B x) = B (f x))
    (he : ∀ b, g (e b) = e (h b)) (t : T) :
    TensorProduct.map f g.toLinearMap (insertionTensor A B e t) =
      insertionTensor A B e (tensorMap f t) := by
  let Q := insertionLift A B e
  let P := TensorProduct.map f g.toLinearMap
  let J := P.prodMap h.toLinearMap
  have hmul (x : L) (s : L ⊗[k] E) :
      P ((LinearMap.mulLeft k (A x)).lTensor L s) =
        (LinearMap.mulLeft k (A (f x))).lTensor L (P s) := by
    induction s using TensorProduct.inductionOn with
    | tmul y a => simp [P, map_mul, hA]
    | add s t hs ht => simp only [map_add, hs, ht]
  have hgen (x : L) (s : State) : J (Q (ιT x) s) = (Q.comp (tensorMap f)) (ιT x) (J s) := by
    change J (Q (ιT x) s) = Q (tensorMap f (ιT x)) (J s)
    rw [tensorMap_ι]
    dsimp only [Q]
    rw [insertionLift_ι, insertionLift_ι]
    apply Prod.ext
    · change P (_ + _) = _ + _
      rw [map_add, hmul]
      simp only [P, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, he]
      rfl
    · change h (s.2 * B x) = h s.2 * B (f x)
      rw [map_mul, hB]
  have H := intertwine_tensorHom J Q (Q.comp (tensorMap f)) hgen t (0, 1)
  have hunit : J (0, 1) = (0, 1) := by simp [J]
  rw [hunit] at H
  exact congrArg Prod.fst H

end Langlands.Algebra.UniversalEnveloping
