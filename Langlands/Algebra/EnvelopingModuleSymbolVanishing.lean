import Langlands.Algebra.EnvelopingModuleSymbolAction
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Vanishing of symbols on the associated graded of an enveloping module -/

open Function Langlands.Algebra

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

variable {k L V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V]

attribute [local instance 100] LieRing.ofAssociativeRing

variable (ρ : UniversalEnvelopingAlgebra k L →ₐ[k] Module.End k V) (W : Submodule k V)

local notation "F" => moduleFiltration L ρ W
local notation "ι" => UniversalEnvelopingAlgebra.ι k (L := L)
local notation "ιS" => SymmetricAlgebra.ι k L
local notation "Φ" => moduleSymmetricAction (L := L) ρ W

/-- A Lie generator that preserves the generating subspace preserves every filtration piece. -/
theorem generator_mem_moduleFiltration_of_stable {x : L} (hx : ∀ w ∈ W, ρ (ι x) w ∈ W)
    (n : ℕ) {v : V} (hv : v ∈ F n) : ρ (ι x) v ∈ F n := by
  rw [moduleFiltration_eq_span] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, ha, w, hw, rfl⟩ := hv
    have hcomm : ι x * a - a * ι x ∈ degreeFiltration k L n :=
      commutator_degreeOne_mem k L (generator_mem_degreeOne k L x) ha
    have heq : ρ (ι x) (ρ a w) = ρ (ι x * a - a * ι x) w + ρ a (ρ (ι x) w) := by
      rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, sub_add_cancel]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_, hcomm, w, hw, rfl⟩)
      (Submodule.subset_span ⟨a, ha, _, hx w hw, rfl⟩)
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv

/-- **A generator preserving the generating subspace has vanishing symbol.** -/
theorem moduleSymmetricAction_ι_eq_zero_of_stable {x : L} (hx : ∀ w ∈ W, ρ (ι x) w ∈ W) :
    Φ (ιS x) = 0 := by
  rw [moduleSymmetricAction_ι]
  refine FilteredModule.linearMap_ext (N := FilteredModule.Graded F) F fun n v => ?_
  rw [moduleLieSymbol_of, LinearMap.zero_apply, FilteredModule.of_eq_zero]
  exact generator_mem_moduleFiltration_of_stable ρ W hx n v.property

variable {d : ℕ}

/-- The entries of the `m`-th power of a matrix of generators have degree at most `m`. -/
theorem matrix_pow_mem_degreeFiltration (A : Matrix (Fin d) (Fin d) L) (m : ℕ) (p q : Fin d) :
    (A.map ι ^ m) p q ∈ degreeFiltration k L m := by
  induction m generalizing p q with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · show (1 : UniversalEnvelopingAlgebra k L) ∈ degreeOne k L ^ 0
      rw [pow_zero]
      exact Submodule.one_le.mp le_rfl
    · exact Submodule.zero_mem _
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [Matrix.map_apply]
    have h1 : ι (A r q) ∈ degreeFiltration k L 1 := by
      rw [degreeFiltration_one]
      exact generator_mem_degreeOne k L _
    exact mul_mem_degreeFiltration k L (ih p r) h1

/-- **Symbols of matrix powers of generators.** For a matrix `A` with entries in `L`, the symbol
`(Aₛᵐ)ₚq ∈ S(L)` of the entry `(Aᵐ)ₚq ∈ U(L)` acts on the associated graded by the shift of degree
`m` induced by `(Aᵐ)ₚq`. -/
theorem moduleSymmetricAction_matrix_pow (A : Matrix (Fin d) (Fin d) L) (m : ℕ) (p q : Fin d)
    (n : ℕ) (v : F n) (j : ℕ) (hj : j = n + m) (h : ρ ((A.map ι ^ m) p q) v ∈ F j) :
    Φ ((A.map ιS ^ m) p q) (FilteredModule.of F n v) =
      FilteredModule.of F j ⟨ρ ((A.map ι ^ m) p q) v, h⟩ := by
  induction m generalizing p q n v j with
  | zero =>
    subst hj
    simp only [pow_zero, Matrix.one_apply]
    split_ifs
    · simp only [map_one, Module.End.one_apply]
    · simp only [map_zero, LinearMap.zero_apply]
      symm
      rw [FilteredModule.of_eq_zero]
      exact Submodule.zero_mem _
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, map_sum, LinearMap.sum_apply]
    simp only [map_mul, Module.End.mul_apply, Matrix.map_apply, moduleSymmetricAction_ι,
      moduleLieSymbol_of]
    have hmem : ∀ r, ρ ((A.map ι ^ m) p r) (ρ (ι (A r q)) v) ∈ F j := fun r => by
      have h1 : ρ (ι (A r q)) v ∈ F (1 + n) :=
        action_moduleFiltration_le (L := L) ρ W
          (by rw [degreeFiltration_one]; exact generator_mem_degreeOne k L _) v.property
      have h2 := action_moduleFiltration_le (L := L) ρ W
        (matrix_pow_mem_degreeFiltration A m p r) h1
      have e : m + (1 + n) = j := by omega
      rwa [e] at h2
    rw [Finset.sum_congr rfl fun r _ => ih p r (n + 1)
      ⟨ρ (ι (A r q)) v, by
        have h1 := action_moduleFiltration_le (L := L) ρ W
          (by rw [degreeFiltration_one]; exact generator_mem_degreeOne k L (A r q)) v.property
        rwa [Nat.add_comm] at h1⟩ j (by omega) (hmem r)]
    rw [← map_sum]
    congr 1
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change _ = ρ ((A.map ι ^ (m + 1)) p q) (v : V)
    rw [pow_succ, Matrix.mul_apply, map_sum, LinearMap.sum_apply]
    simp only [map_mul, Module.End.mul_apply, Matrix.map_apply]

/-- If the trace of the `m`-th power of a matrix of generators acts by a scalar and `m ≥ 1`, then
the trace of the `m`-th power of the symbol matrix acts by zero on the associated graded. -/
theorem moduleSymmetricAction_trace_pow_eq_zero (A : Matrix (Fin d) (Fin d) L) {m : ℕ}
    (hm : 1 ≤ m) (c : k) (hc : ρ (Matrix.trace (A.map ι ^ m)) = algebraMap k _ c) :
    Φ (Matrix.trace (A.map ιS ^ m)) = 0 := by
  refine FilteredModule.linearMap_ext (N := FilteredModule.Graded F) F fun n v => ?_
  rw [LinearMap.zero_apply]
  have hv : ∀ p, ρ ((A.map ι ^ m) p p) v ∈ F (n + m) := fun p => by
    have h := action_moduleFiltration_le (L := L) ρ W (matrix_pow_mem_degreeFiltration A m p p)
      v.property
    rwa [Nat.add_comm] at h
  simp only [Matrix.trace, Matrix.diag, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_congr rfl fun p _ =>
    moduleSymmetricAction_matrix_pow ρ W A m p p n v (n + m) rfl (hv p), ← map_sum,
    FilteredModule.of_eq_zero]
  have hsum : ((∑ p, (⟨ρ ((A.map ι ^ m) p p) v, hv p⟩ : F (n + m)) : F (n + m)) : V) =
      c • (v : V) := by
    rw [Submodule.coe_sum]
    simp only
    rw [← LinearMap.sum_apply, ← map_sum]
    change ρ (Matrix.trace (A.map ι ^ m)) v = _
    rw [hc, Module.algebraMap_end_apply]
  rw [hsum]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  change c • (v : V) ∈ F (n + m')
  exact Submodule.smul_mem _ c (moduleFiltration_mono (L := L) ρ W (by omega) v.property)

end Langlands.Algebra.UniversalEnveloping
