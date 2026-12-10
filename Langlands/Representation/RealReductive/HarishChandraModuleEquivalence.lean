import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # Equivalence on the smooth compact-finite vectors -/

open Filter
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {π : FrechetRepresentation.{v, w} G} {τ : FrechetRepresentation.{v, w'} G}

section Intertwiner

variable (f : π.Space →L[ℂ] τ.Space)
  (hf : ∀ g x, f (π.action g x) = τ.action g (f x))

include hf

private theorem hasLieDerivativeFrechet_map {X : R.lieAlgebra} {x y : π.Space}
    (h : HasLieDerivativeFrechet R π X x y) :
    HasLieDerivativeFrechet R τ X (f x) (f y) := by
  unfold HasLieDerivativeFrechet at h ⊢
  refine ((f.continuous.tendsto y).comp h).congr fun t => ?_
  change f (((t⁻¹ : ℝ) : ℂ) • (π.action (R.exp (t • X)) x - x)) =
    ((t⁻¹ : ℝ) : ℂ) • (τ.action (R.exp (t • X)) (f x) - f x)
  rw [map_smul, map_sub, hf]

private theorem iteratedLieDerivativeFrechet_map {x : π.Space} (hx : x ∈ smoothVectorsFrechet R π)
    (l : List R.lieAlgebra) :
    iteratedLieDerivativeFrechet R τ l (f x) = f (iteratedLieDerivativeFrechet R π l x) := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    rw [iteratedLieDerivativeFrechet_cons, ih]
    exact (hasLieDerivativeFrechet_map f hf ((hx l).1 X)).lieDerivativeFrechet_eq

private theorem mem_smoothVectorsFrechet_map {x : π.Space} (hx : x ∈ smoothVectorsFrechet R π) :
    f x ∈ smoothVectorsFrechet R τ := by
  rw [mem_smoothVectorsFrechet_iff]
  intro l
  refine ⟨fun X => ?_, ?_⟩
  · rw [iteratedLieDerivativeFrechet_map f hf hx l, iteratedLieDerivativeFrechet_map f hf hx]
    exact hasLieDerivativeFrechet_map f hf ((hx l).1 X)
  · rw [iteratedLieDerivativeFrechet_map f hf hx l]
    simpa only [Function.comp_def, hf] using f.continuous.comp (hx l).2

private noncomputable def harishChandraMap :
    harishChandraSpace R π →ₗ[ℂ] harishChandraSpace R τ :=
  (f.toLinearMap.comp (harishChandraSpace R π).subtype).codRestrict
    (harishChandraSpace R τ) fun x => by
      obtain ⟨hK, hs⟩ := (mem_harishChandraSpace_iff R π x).1 x.2
      refine ⟨?_, mem_smoothVectorsFrechet_map f hf hs⟩
      let T : Representation.IntertwiningMap
          (π.linearRepresentation.comp R.maximalCompact.subtype)
          (τ.linearRepresentation.comp R.maximalCompact.subtype) :=
        { toLinearMap := f.toLinearMap
          isIntertwining' := fun k => LinearMap.ext fun y => hf (k : G) y }
      exact FiniteVectors.IsFiniteVector.map T hK

end Intertwiner

/-- A continuous equivalence of Fréchet representations induces an equivalence of
their Harish-Chandra modules whenever the compact and Lie actions are given. -/
theorem isEquivalent_harishChandraModule
    (e : π.Space ≃L[ℂ] τ.Space) (he : ∀ g x, e (π.action g x) = τ.action g (e x))
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {ρ' : Representation ℂ R.maximalCompact (harishChandraSpace R τ)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    {dτ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R τ)}
    (hπ : IsHarishChandraModuleOf R π ρ dπ) (hτ : IsHarishChandraModuleOf R τ ρ' dτ) :
    (GKModule.ofRepresentation π ρ dπ hπ).IsEquivalent
      (GKModule.ofRepresentation τ ρ' dτ hτ) := by
  have hes : ∀ g y, e.symm (τ.action g y) = π.action g (e.symm y) := by
    intro g y
    apply e.injective
    simpa only [e.apply_symm_apply] using (he g (e.symm y)).symm
  let forward := harishChandraMap (R := R) e.toContinuousLinearMap he
  let backward := harishChandraMap (R := R) e.symm.toContinuousLinearMap hes
  let E : harishChandraSpace R π ≃ₗ[ℂ] harishChandraSpace R τ :=
    { forward with
      invFun := backward
      left_inv := fun x => Subtype.ext (e.symm_apply_apply (x : π.Space))
      right_inv := fun y => Subtype.ext (e.apply_symm_apply (y : τ.Space)) }
  refine ⟨E, ?_⟩
  change (∀ (k : R.maximalCompact) (x : harishChandraSpace R π), E (ρ k x) = ρ' k (E x)) ∧
    ∀ (Z : R.complexLieAlgebra) (x : harishChandraSpace R π), E (dπ Z x) = dτ Z (E x)
  constructor
  · intro k x
    apply Subtype.ext
    change e (ρ k x : π.Space) = (ρ' k (E x) : τ.Space)
    rw [hπ.1, hτ.1]
    exact he (k : G) x
  · intro Z x
    have hreal (X : R.lieAlgebra) :
        E (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x) = dτ ((1 : ℂ) ⊗ₜ[ℝ] X) (E x) := by
      apply Subtype.ext
      change e (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x : π.Space) =
        (dτ ((1 : ℂ) ⊗ₜ[ℝ] X) (E x) : τ.Space)
      rw [hπ.2.1, hτ.2.1]
      have hs := ((mem_harishChandraSpace_iff R π x).1 x.2).2
      change e (lieDerivativeFrechet R π X x) = lieDerivativeFrechet R τ X (e x)
      exact (iteratedLieDerivativeFrechet_map e.toContinuousLinearMap he hs [X]).symm
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc]
      simp only [map_smul, LinearMap.smul_apply, hreal]
    | add A B hA hB =>
      simp only [map_add, LinearMap.add_apply, hA, hB]

/-- The derivative condition determines the Lie action on a given Harish-Chandra space. -/
theorem IsHarishChandraModuleOf.lieAction_eq
    {ρ ρ' : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ dπ' : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (hπ : IsHarishChandraModuleOf R π ρ dπ) (hπ' : IsHarishChandraModuleOf R π ρ' dπ') :
    dπ = dπ' := by
  have hreal (X : R.lieAlgebra) : dπ ((1 : ℂ) ⊗ₜ[ℝ] X) = dπ' ((1 : ℂ) ⊗ₜ[ℝ] X) := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext ((hπ.2.1 X x).trans (hπ'.2.1 X x).symm)
  ext Z : 1
  induction Z using TensorProduct.inductionOn with
  | tmul c X =>
    have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, hreal]
  | add A B hA hB =>
    rw [map_add, map_add, hA, hB]

end Langlands.RealReductive
