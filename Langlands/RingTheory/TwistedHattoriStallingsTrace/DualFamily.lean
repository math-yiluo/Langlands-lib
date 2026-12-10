import Langlands.RingTheory.TwistedHattoriStallingsTrace
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Finite dual families: constructions

A finite family `x_i ∈ P`, `f_i ∈ Hom_B(P, B)` over a ring `B` (unital, not necessarily
commutative) is a *dual family* of the left `B`-module `P` when `y = Σ_i f_i(y) • x_i` for every
`y ∈ P`. This file proves:

* a module with a finite dual family is finitely generated and projective
  (`Langlands.finite_of_dualFamily`, `Langlands.projective_of_dualFamily`);
* a basis indexed by a finite type is a dual family (`Langlands.basis_dualFamily`);
* dual families of `P₁` and `P₂` give one of `P₁ × P₂` (`Langlands.prod_dualFamily`);
* for an idempotent `p`, the element `p` and the inclusion `B p → B` form a dual family of the
  left ideal `B p` (`Langlands.span_singleton_dualFamily`).
-/

namespace Langlands

universe u v w w₁ w₂

section General

variable {B : Type u} [Ring B] {P : Type v} [AddCommGroup P] [Module B P]
  {ι : Type w} [Fintype ι] {x : ι → P} {f : ι → (P →ₗ[B] B)}

/-- A module with a finite dual family is finitely generated: the `x_i` span it. -/
theorem finite_of_dualFamily (hx : ∀ y : P, ∑ i, f i y • x i = y) : Module.Finite B P := by
  classical
  refine ⟨⟨Finset.univ.image x, ?_⟩⟩
  refine eq_top_iff.2 fun y _ => ?_
  rw [← hx y]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp

/-- A module with a finite dual family is projective: `y ↦ Σ_i f_i(y) • [x_i]` is a section of
the map `P →₀ B → P`. -/
theorem projective_of_dualFamily (hx : ∀ y : P, ∑ i, f i y • x i = y) :
    Module.Projective B P := by
  rw [Module.projective_def']
  refine ⟨∑ i, (f i).smulRight (Finsupp.single (x i) (1 : B)), ?_⟩
  ext y
  simp [map_sum, Finsupp.linearCombination_single, hx y]

/-- A basis indexed by a finite type, with its coordinate forms, is a dual family. -/
theorem basis_dualFamily (b : Module.Basis ι B P) (y : P) : ∑ i, b.coord i y • b i = y := by
  simp [Module.Basis.coord_apply]

end General

section Prod

variable {B : Type u} [Ring B]
  {P₁ : Type v} [AddCommGroup P₁] [Module B P₁] {P₂ : Type w} [AddCommGroup P₂] [Module B P₂]
  {I₁ : Type w₁} [Fintype I₁] {x₁ : I₁ → P₁} {f₁ : I₁ → (P₁ →ₗ[B] B)}
  {I₂ : Type w₂} [Fintype I₂] {x₂ : I₂ → P₂} {f₂ : I₂ → (P₂ →ₗ[B] B)}

/-- Dual families `(x₁ i, f₁ i)` of `P₁` and `(x₂ j, f₂ j)` of `P₂` give the dual family of
`P₁ × P₂`, indexed by `I₁ ⊕ I₂`, made of the `(x₁ i, 0)` with the forms `f₁ i ∘ fst` and the
`(0, x₂ j)` with the forms `f₂ j ∘ snd`. -/
theorem prod_dualFamily (h₁ : ∀ y : P₁, ∑ i, f₁ i y • x₁ i = y)
    (h₂ : ∀ y : P₂, ∑ j, f₂ j y • x₂ j = y) (y : P₁ × P₂) :
    ∑ k, Sum.elim (fun i => (f₁ i).comp (LinearMap.fst B P₁ P₂))
        (fun j => (f₂ j).comp (LinearMap.snd B P₁ P₂)) k y •
      Sum.elim (fun i => ((x₁ i, 0) : P₁ × P₂)) (fun j => ((0, x₂ j) : P₁ × P₂)) k = y := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply]
  ext
  · simp [Prod.fst_sum, h₁ y.1]
  · simp [Prod.snd_sum, h₂ y.2]

end Prod

section Idempotent

variable {B : Type u} [Ring B] {p : B}

/-- For `y` in the left ideal `B p` of an idempotent `p`, `y * p = y`. -/
theorem mul_eq_self_of_mem_span_singleton (hp : IsIdempotentElem p) {y : B}
    (hy : y ∈ Submodule.span B {p}) : y * p = y := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [smul_eq_mul, mul_assoc, hp.eq]

/-- For an idempotent `p`, the one-element family made of `p ∈ B p` and of the inclusion
`B p → B` is a dual family of the left ideal `B p`: `y = y • p` for `y ∈ B p`. -/
theorem span_singleton_dualFamily (hp : IsIdempotentElem p) (y : Submodule.span B {p}) :
    ∑ _i : Unit, (Submodule.span B {p}).subtype y •
      (⟨p, Submodule.mem_span_singleton_self p⟩ : Submodule.span B {p}) = y := by
  apply Subtype.ext
  simp only [Finset.univ_unique, Finset.sum_singleton, Submodule.subtype_apply,
    Submodule.coe_smul, smul_eq_mul]
  exact mul_eq_self_of_mem_span_singleton hp y.2

end Idempotent


end Langlands
