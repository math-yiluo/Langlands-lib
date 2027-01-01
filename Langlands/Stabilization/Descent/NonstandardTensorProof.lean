import Langlands.Stabilization.Descent.NonstandardTensor
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Separating algebraic distribution tensors by product evaluations -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.SimultaneousTransfer Module
open scoped TensorProduct

private theorem local_evaluation (A : Tests.{0,0}) (M : Submodule ℂ (Dual ℂ A.Q))
    (s : Set M) (hs : s.Finite) (φ : Dual ℂ M) :
    ∃ f : A.Test, ∀ d ∈ s, d.val (A.classOf f) = φ d := by
  let W := Submodule.span ℂ s
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ hs
  let B : W →ₗ[ℂ] A.Q →ₗ[ℂ] ℂ := M.subtype.comp W.subtype
  have hi : Function.Injective B := M.subtype_injective.comp W.subtype_injective
  let ψ : W →ₗ[ℂ] ℂ := φ.comp W.subtype
  have hsB : Function.Surjective B.flip :=
    (LinearMap.flip_surjective_iff₁ (K := ℂ) (V₁ := W) (V₂ := A.Q) (B := B)).mpr hi
  obtain ⟨x, hx⟩ := hsB ψ
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective x
  exact ⟨f, fun d hd => DFunLike.congr_fun hx ⟨d, Submodule.subset_span hd⟩⟩

variable {V : Type} [Fintype V] (A : V → Tests.{0,0})
  (M : ∀ v, Submodule ℂ (Dual ℂ (A v).Q))

theorem productEvaluation_tprod (f : ∀ v, (A v).Test) (d : ∀ v, M v) :
    productEvaluation A M f (PiTensorProduct.tprod ℂ d) =
      ∏ v, (d v).val ((A v).classOf (f v)) := by
  rw [productEvaluation, LinearMap.flip_apply, LinearMap.comp_apply,
    PiTensorProduct.map_tprod, PiTensorProduct.dualDistrib_apply]
  rfl

private theorem coord_evaluation {ι : V → Type} (b : ∀ v, Basis (ι v) ℂ (M v))
    (x : ⨂[ℂ] v, ↥(M v)) (i : ∀ v, ι v) :
    ∃ f : ∀ v, (A v).Test, productEvaluation A M f x = (Basis.piTensorProduct b).coord i x := by
  classical
  let B := Basis.piTensorProduct b
  let s := (B.repr x).support
  let t (v : V) := (fun k : ∀ v, ι v => b v (k v)) '' (s : Set _)
  choose f hf using fun v => local_evaluation (A v) (M v) (t v)
    (s.finite_toSet.image _) ((b v).coord (i v))
  have eq (k : ∀ v, ι v) (hk : k ∈ s) :
      productEvaluation A M f (B k) = B.coord i (B k) := by
    dsimp only [B]
    rw [Basis.piTensorProduct_apply, productEvaluation_tprod, Basis.coord_apply,
      Basis.piTensorProduct_repr_tprod_apply]
    apply Finset.prod_congr rfl
    exact fun v _ => hf v _ ⟨k, hk, rfl⟩
  refine ⟨f, ?_⟩
  rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_sum]
  exact Finset.sum_congr rfl fun k hk => by rw [map_smul, map_smul, eq k hk]

theorem productEvaluation_ext (x y : ⨂[ℂ] v, ↥(M v))
    (h : ∀ f, productEvaluation A M f x = productEvaluation A M f y) : x = y := by
  let b := fun v => Module.Free.chooseBasis ℂ ↥(M v)
  apply (Basis.piTensorProduct b).ext_elem
  intro i
  obtain ⟨f, hf⟩ := coord_evaluation A M b (x - y) i
  rw [map_sub, map_sub, h, sub_self] at hf
  exact sub_eq_zero.mp hf.symm

theorem nonstandardTensor : NonstandardTensorStatement := by
  intro V _ A M
  refine ⟨productEvaluation_ext A M, ?_⟩
  intro B N j m hm hj x y
  have transport (f : ∀ v, (A v).Test) (g : ∀ v, (B v).Test) (h : ∀ v, m v (f v) (g v)) :
      productEvaluation A M f = (productEvaluation B N g).comp (PiTensorProduct.map j) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro d
    change productEvaluation A M f (PiTensorProduct.tprod ℂ d) =
      productEvaluation B N g (PiTensorProduct.map j (PiTensorProduct.tprod ℂ d))
    rw [PiTensorProduct.map_tprod, productEvaluation_tprod, productEvaluation_tprod]
    exact Finset.prod_congr rfl (fun v _ => hj v (d v) _ _ (h v))
  constructor
  · rintro rfl f g h
    exact DFunLike.congr_fun (transport f g h) x
  · intro h
    apply productEvaluation_ext B N
    intro g
    choose f hf using fun v => hm v (g v)
    exact (DFunLike.congr_fun (transport f g hf) x).symm.trans (h f g hf)

end Langlands.Stabilization.Descent.Nonstandard
