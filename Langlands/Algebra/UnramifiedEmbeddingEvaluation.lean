import Langlands.Algebra.EtaleGraphIdempotent
import Langlands.Algebra.SeparableTensor
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Evaluation of unramified algebras over a domain -/

set_option autoImplicit false
noncomputable section

universe u v w
open scoped TensorProduct

namespace Langlands.Algebra.SeparableTensor

open GraphIdempotent

variable {R : Type u} {B : Type v} {S : Type w} [CommRing R] [CommRing B] [CommRing S]
  [Algebra R B] [Algebra R S]

private theorem lift_comm (φ : B →ₐ[R] S) (x : B ⊗[R] S) :
    AlgHom.liftEquiv R S B S φ (Algebra.TensorProduct.comm R B S x) = graphMul φ x := by
  induction x using TensorProduct.inductionOn with
  | tmul b s => exact mul_comm s (φ b)
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Algebra.FormallyUnramified R B] [Algebra.EssFiniteType R B]

/-- The factor on which scalar extension acts by a prescribed algebra map. -/
theorem exists_evaluation_element (φ : B →ₐ[R] S) :
    ∃ e : S ⊗[R] B, AlgHom.liftEquiv R S B S φ e = 1 ∧
      ∀ x : S ⊗[R] B, e * algebraMap S (S ⊗[R] B) (AlgHom.liftEquiv R S B S φ x) = e * x := by
  obtain ⟨e,he⟩ := exists_isGraphIdempotent φ
  refine ⟨Algebra.TensorProduct.comm R B S e, (lift_comm φ e).trans he.graphMul_eq_one, ?_⟩
  intro x
  obtain ⟨y,rfl⟩ := (Algebra.TensorProduct.comm R B S).surjective x
  rw [lift_comm, mul_comm, mul_comm _ (Algebra.TensorProduct.comm R B S y)]
  have h := congrArg (Algebra.TensorProduct.comm R B S) (he.mul_eq y)
  rw [map_mul, map_mul, Algebra.TensorProduct.comm_tmul] at h
  exact h.symm

variable [IsDomain S]

omit [Algebra.FormallyUnramified R B] [Algebra.EssFiniteType R B] in
/-- Distinct evaluations kill each other's graph idempotents. -/
theorem evaluation_zero_of_ne {φ ψ : B →ₐ[R] S} (hne : ψ ≠ φ)
    {e : S ⊗[R] B} (he : ∀ x : S ⊗[R] B,
      e * algebraMap S (S ⊗[R] B) (AlgHom.liftEquiv R S B S φ x) = e * x) :
    AlgHom.liftEquiv R S B S ψ e = 0 := by
  by_contra hn
  apply hne
  apply (AlgHom.liftEquiv R S B S).injective
  apply AlgHom.ext
  intro x
  have h := congrArg (AlgHom.liftEquiv R S B S ψ) (he x)
  rw [map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply] at h
  exact (mul_left_cancel₀ hn h).symm

variable (R B S) [Finite (B →ₐ[R] S)]

/-- The graph idempotents interpolate arbitrary tuples of values over a domain. -/
theorem embeddingEvaluation_surjective_of_unramified :
    Function.Surjective (embeddingEvaluation R B S) := by
  classical
  let := Fintype.ofFinite (B →ₐ[R] S)
  choose e he hs using (exists_evaluation_element (R := R) (B := B) (S := S))
  intro x
  refine ⟨∑ φ, algebraMap S (S ⊗[R] B) (x φ) * e φ, ?_⟩
  funext ψ
  rw [embeddingEvaluation_apply, map_sum, Finset.sum_eq_single ψ]
  · rw [map_mul, AlgHom.commutes, he, mul_one, Algebra.algebraMap_self_apply]
  · intro φ _ h
    rw [map_mul, evaluation_zero_of_ne (Ne.symm h) (hs φ), mul_zero]
  · simp

/-- A finite free unramified algebra splits when the number of maps to a domain
is at least its rank. -/
theorem embeddingEvaluation_bijective_of_unramified [Module.Free R B] [Module.Finite R B]
    (h : Module.finrank R B ≤ Nat.card (B →ₐ[R] S)) :
    Function.Bijective (embeddingEvaluation R B S) := by
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  let := Fintype.ofFinite (B →ₐ[R] S)
  apply OrzechProperty.bijective_of_surjective_of_finrank_le (embeddingEvaluation R B S).toLinearMap
    (embeddingEvaluation_surjective_of_unramified R B S)
  rw [Module.finrank_baseChange, Module.finrank_pi, ← Nat.card_eq_fintype_card]
  exact h

/-- The splitting isomorphism furnished by the rank bound. -/
def unramifiedEmbeddingEquiv [Module.Free R B] [Module.Finite R B]
    (h : Module.finrank R B ≤ Nat.card (B →ₐ[R] S)) :
    S ⊗[R] B ≃ₐ[S] ((B →ₐ[R] S) → S) :=
  AlgEquiv.ofBijective _ (embeddingEvaluation_bijective_of_unramified R B S h)

end Langlands.Algebra.SeparableTensor
