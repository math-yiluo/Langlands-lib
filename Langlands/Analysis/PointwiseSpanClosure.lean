import Langlands.Analysis.ComplexSubmoduleClosure
import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Closure of a span of functions for pointwise convergence

For an arbitrary type `X`, the continuous linear functionals on `X → ℂ` with the
product topology are the finite linear combinations of evaluations. Hence a function
lies in the closure of the span of a set of functions exactly when every finite
combination of evaluations that vanishes on the set vanishes at the function.
-/

set_option autoImplicit false

namespace Langlands.Analysis

variable {X : Type*}

/-- A function `F : X → ℂ` lies in the closure, for the product topology, of the span
of `S` exactly when every finitely supported combination of evaluations that
vanishes on `S` vanishes at `F`. -/
theorem mem_closure_span_iff_finsupp (S : Set (X → ℂ)) (F : X → ℂ) :
    F ∈ closure (Submodule.span ℂ S : Set (X → ℂ)) ↔
      ∀ a : X →₀ ℂ, (∀ s ∈ S, (a.sum fun x c => c * s x) = 0) →
        (a.sum fun x c => c * F x) = 0 := by
  let ev (a : X →₀ ℂ) : (X → ℂ) →L[ℂ] ℂ :=
    a.sum fun x c => c • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : X => ℂ) x
  have hev (a : X →₀ ℂ) (v : X → ℂ) : ev a v = a.sum fun x c => c * v x := by
    simp [ev, Finsupp.sum]
  constructor
  · intro hF a ha
    have hsub : (Submodule.span ℂ S : Set (X → ℂ)) ⊆ {v | ev a v = 0} := by
      intro v hv
      refine Submodule.span_induction (p := fun v _ => ev a v = 0) ?_ ?_ ?_ ?_ hv
      · intro s hs
        rw [hev]
        exact ha s hs
      · exact map_zero _
      · intro x y _ _ hx hy
        rw [map_add, hx, hy, add_zero]
      · intro c x _ hx
        rw [map_smul, hx, smul_zero]
    have hclosed : IsClosed {v : X → ℂ | ev a v = 0} :=
      isClosed_eq (ev a).continuous continuous_const
    rw [← hev]
    exact closure_minimal hsub hclosed hF
  · intro hF
    change F ∈ (Submodule.span ℂ S).topologicalClosure
    apply mem_topologicalClosure_of_forall_complex_annihilator
    intro ℓ hℓ
    have hspan : ℓ.toLinearMap ∈ Submodule.span ℂ
        (Set.range fun x : X => (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ)) :=
      (LinearMap.mem_span_iff_continuous ℓ.toLinearMap).2 ℓ.continuous
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hspan
    have hℓ' (v : X → ℂ) : ℓ v = a.sum fun x c => c * v x := by
      rw [← ContinuousLinearMap.coe_coe, ← ha]
      simp [Finsupp.sum]
    rw [hℓ']
    exact hF a fun s hs => (hℓ' s).symm.trans (hℓ s (Submodule.subset_span hs))

end Langlands.Analysis
