import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Constructions

/-! # Closure of a span in a product of copies of a field -/

open Filter Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {K I : Type*} [Field K]

/-- If every finitely supported coefficient vector annihilating a set `S` of functions also
annihilates `v`, then on every finite set of indices `v` agrees with an element of the span
of `S`. -/
theorem exists_mem_span_eqOn_of_forall_finsupp {S : Set (I → K)} {v : I → K}
    (h : ∀ c : I →₀ K, (∀ θ ∈ S, c.sum (fun i s => s * θ i) = 0) →
      c.sum (fun i s => s * v i) = 0)
    (J : Finset I) : ∃ w ∈ Submodule.span K S, ∀ i ∈ J, w i = v i := by
  classical
  let π : (I → K) →ₗ[K] (J → K) := LinearMap.funLeft K K (Subtype.val : J → I)
  by_contra hne
  have hx : π v ∉ (Submodule.span K S).map π := by
    rintro ⟨w, hw, hwv⟩
    exact hne ⟨w, hw, fun i hi => congrFun hwv ⟨i, hi⟩⟩
  obtain ⟨f, hfv, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  let c : I →₀ K := Finsupp.onFinset J
    (fun i => if hi : i ∈ J then f (fun k => if (⟨i, hi⟩ : J) = k then 1 else 0) else 0)
    (by
      intro i hi
      by_contra h'
      exact hi (by simp [h']))
  have hc : ∀ w : I → K, c.sum (fun i s => s * w i) = f (π w) := by
    intro w
    rw [Finsupp.onFinset_sum _ (fun _ => zero_mul _), LinearMap.pi_apply_eq_sum_univ f (π w),
      ← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [j.2, ↓reduceDIte, Subtype.coe_eta, smul_eq_mul, π, LinearMap.funLeft_apply]
    ring
  apply hfv
  rw [← hc]
  refine h c fun θ hθ => ?_
  rw [hc]
  have hmem : f (π θ) ∈ ((Submodule.span K S).map π).map f :=
    Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (Submodule.subset_span hθ))
  rwa [hf, Submodule.mem_bot] at hmem

/-- In the product topology on `I → K`, a function `v` lies in the closure of the span of a
set `S` as soon as every finitely supported coefficient vector annihilating `S` also
annihilates `v`. -/
theorem mem_closure_span_of_forall_finsupp [TopologicalSpace K] {S : Set (I → K)}
    {v : I → K}
    (h : ∀ c : I →₀ K, (∀ θ ∈ S, c.sum (fun i s => s * θ i) = 0) →
      c.sum (fun i s => s * v i) = 0) :
    v ∈ closure (Submodule.span K S : Set (I → K)) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨J, hJ, t, ht, hsub⟩ := hU
  obtain ⟨w, hw, hwv⟩ := exists_mem_span_eqOn_of_forall_finsupp h hJ.toFinset
  refine ⟨w, hsub fun i hi => ?_, hw⟩
  rw [hwv i (hJ.mem_toFinset.2 hi)]
  exact mem_of_mem_nhds (ht i)

end Langlands.Analysis
