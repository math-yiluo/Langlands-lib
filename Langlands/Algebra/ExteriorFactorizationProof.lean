import Langlands.Algebra.ExteriorFactorization
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Projection

/-! # Equivariant exterior factorization by ordered multiplication -/

namespace Langlands.Algebra

open scoped TensorProduct

universe u v w

namespace ExteriorFactorization

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
  {W : Type w} [AddCommGroup W] [Module F W]

private theorem map_twice {X : Type*} [AddCommGroup X] [Module F X]
    (f : V →ₗ[F] W) (g : W →ₗ[F] X) (a : ExteriorAlgebra F V) :
    ExteriorAlgebra.map g (ExteriorAlgebra.map f a) = ExteriorAlgebra.map (g.comp f) a :=
  DFunLike.congr_fun (ExteriorAlgebra.map_comp_map f g) a

private noncomputable def liftEquiv (d : V ≃ₗ[F] W) :
    ExteriorAlgebra F V ≃ₐ[F] ExteriorAlgebra F W :=
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map d.toLinearMap) (ExteriorAlgebra.map d.symm.toLinearMap)
    (by rw [ExteriorAlgebra.map_comp_map, d.comp_symm, ExteriorAlgebra.map_id])
    (by rw [ExteriorAlgebra.map_comp_map, d.symm_comp, ExteriorAlgebra.map_id])

private theorem ordered (i : V →ₗ[F] W) (U : Submodule F W)
    (hi : Function.Injective i) (hc : IsCompl i.range U) :
    ∃ e : (ExteriorAlgebra F V ⊗[F] ExteriorAlgebra F U) ≃ₗ[F] ExteriorAlgebra F W,
      ∀ a b, e (a ⊗ₜ[F] b) = ExteriorAlgebra.map i a * ExteriorAlgebra.map U.subtype b := by
  let d := ((LinearEquiv.ofInjective i hi).prodCongr (LinearEquiv.refl F U)).trans
    (Submodule.prodEquivOfIsCompl i.range U hc)
  have hd₁ : d.toLinearMap.comp (LinearMap.inl F V U) = i := by
    ext x
    change i x + 0 = i x
    exact add_zero _
  have hd₂ : d.toLinearMap.comp (LinearMap.inr F V U) = U.subtype := by
    ext x
    change i 0 + x.val = x.val
    rw [map_zero, zero_add]
  let c := GradedTensorProduct.of F (fun p : ℕ => ⋀[F]^p V) (fun q : ℕ => ⋀[F]^q U)
  refine ⟨(c.trans (ExteriorAlgebra.prodEquivTensor F V U).symm.toLinearEquiv).trans
    (liftEquiv d).toLinearEquiv, ?_⟩
  intro a b
  change ExteriorAlgebra.map d.toLinearMap (ExteriorAlgebra.map (LinearMap.inl F V U) a *
    ExteriorAlgebra.map (LinearMap.inr F V U) b) = _
  rw [map_mul, map_twice, map_twice, hd₁, hd₂]

private theorem degree (i : V →ₗ[F] W) (U : Submodule F W)
    (e : (ExteriorAlgebra F V ⊗[F] ExteriorAlgebra F U) ≃ₗ[F] ExteriorAlgebra F W)
    (he : ∀ a b, e (a ⊗ₜ[F] b) = ExteriorAlgebra.map i a * ExteriorAlgebra.map U.subtype b)
    (n : ℕ) :
    (Submodule.span F {t | ∃ (p q : ℕ) (a : ⋀[F]^p V) (b : ⋀[F]^q U),
      p + q = n ∧ t = a.val ⊗ₜ[F] b.val}).map e.toLinearMap = ⋀[F]^n W := by
  let D := fun k : ℕ => ⋀[F]^k W
  let P := (Submodule.span F {t | ∃ (p q : ℕ) (a : ⋀[F]^p V) (b : ⋀[F]^q U),
    p + q = n ∧ t = a.val ⊗ₜ[F] b.val}).map e.toLinearMap
  have homogeneous (p q : ℕ) (a : ⋀[F]^p V) (b : ⋀[F]^q U) :
      e (a.val ⊗ₜ[F] b.val) ∈ D (p + q) := by
    rw [he, ← exteriorPower.coe_map, ← exteriorPower.coe_map]
    exact SetLike.mul_mem_graded (exteriorPower.map p i a).property
      (exteriorPower.map q U.subtype b).property
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, q, a, b, rfl, rfl⟩
    exact homogeneous p q a b
  have projected (t : ExteriorAlgebra F V ⊗[F] ExteriorAlgebra F U) :
      GradedAlgebra.proj D n (e t) ∈ P := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add]; exact P.add_mem hx hy
    | tmul a b =>
      induction a using DirectSum.Decomposition.inductionOn (fun p : ℕ => ⋀[F]^p V) with
      | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]; exact P.zero_mem
      | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add]; exact P.add_mem hx hy
      | @homogeneous p a =>
        induction b using DirectSum.Decomposition.inductionOn (fun q : ℕ => ⋀[F]^q U) with
        | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]; exact P.zero_mem
        | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add]; exact P.add_mem hx hy
        | @homogeneous q b =>
          have hab := homogeneous p q a b
          by_cases h : p + q = n
          · refine ⟨a.val ⊗ₜ[F] b.val, Submodule.subset_span ⟨p, q, a, b, h, rfl⟩, ?_⟩
            rw [← h]
            exact (DirectSum.decompose_of_mem_same D hab).symm
          · have hz : GradedAlgebra.proj D n (e (a.val ⊗ₜ[F] b.val)) = 0 :=
              DirectSum.decompose_of_mem_ne D hab h
            rw [hz]
            exact P.zero_mem
  intro y hy
  obtain ⟨t, rfl⟩ := e.surjective y
  have h : GradedAlgebra.proj D n (e t) = e t := DirectSum.decompose_of_mem_same D hy
  exact h ▸ projected t

end ExteriorFactorization

open ExteriorFactorization in
/-- Factorization of the exterior algebra along an invariant complement. -/
theorem exteriorFactorization : ExteriorFactorizationStatement.{u,v,w} := by
  intro F _ V _ _ W _ _ i U hi hc
  obtain ⟨e, he⟩ := ordered i U hi hc
  refine ⟨e, he, ?_, degree i U e he, ?_⟩
  · intro a t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
    | tmul x y => rw [TensorProduct.smul_tmul', smul_eq_mul, he, he, map_mul, mul_assoc]
  intro σ τ hστ h t
  have h₁ : τ.comp i = i.comp σ := LinearMap.ext hστ
  have h₂ : τ.comp U.subtype = U.subtype.comp (τ.restrict h) := rfl
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x y =>
    rw [TensorProduct.map_tmul, he, he, map_mul]
    simp only [AlgHom.toLinearMap_apply, map_twice, h₁, h₂]

end Langlands.Algebra
