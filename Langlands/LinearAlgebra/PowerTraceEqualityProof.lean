import Langlands.LinearAlgebra.PowerTraceEquality
import Mathlib.Algebra.Group.Pi.Units

/-! # Equality of weighted power traces from eventual equality -/

namespace Langlands.LinearAlgebra

/-- Multiplication by `a ^ N` carries the span of all powers onto itself, so equality
of two linear forms on powers of a unit can be tested starting at any exponent. -/
private theorem eq_on_powers_of_tail {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {a : A} (ha : IsUnit a) (f g : A →ₗ[K] K) (N : ℕ)
    (h : ∀ n ≥ N, f (a ^ n) = g (a ^ n)) (n : ℕ) : f (a ^ n) = g (a ^ n) := by
  let s := Set.range (fun m : ℕ => a ^ m)
  let e : A ≃ₗ[K] A := LinearEquiv.ofBijective (LinearMap.mulLeft K (a ^ N))
    (IsUnit.isUnit_iff_mulLeft_bijective.mp (ha.pow N))
  have shift (m : ℕ) : e (a ^ m) = a ^ (N + m) := (pow_add a N m).symm
  have hsub : e '' s ⊆ s := by
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨N + m, (shift m).symm⟩
  have hspan : Submodule.span K (e '' s) = Submodule.span K s := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono hsub) ?_
    have hd := e.finrank_map_eq (Submodule.span K s)
    rw [Submodule.map_span] at hd
    exact hd
  have heq : Set.EqOn f g (e '' s) := by
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    rw [shift]
    exact h _ (Nat.le_add_right N m)
  apply LinearMap.eqOn_span heq
  rw [hspan]
  exact Submodule.subset_span ⟨n, rfl⟩

/-- Two finite weighted sums of power traces that agree eventually agree everywhere. -/
theorem powerTraceEquality : PowerTraceEqualityStatement := by
  intro K _ ι _ ι' _ V _ _ _ V' _ _ _ c c' F F' N h n
  let A := ∀ i, Module.End K (V i)
  let B := ∀ i, Module.End K (V' i)
  let a : A × B := (fun i => (F i).toLinearMap, fun i => (F' i).toLinearMap)
  have ha : IsUnit a := Prod.isUnit_iff.mpr
    ⟨Pi.isUnit_iff.mpr fun i => (Module.End.isUnit_iff _).mpr (F i).bijective,
     Pi.isUnit_iff.mpr fun i => (Module.End.isUnit_iff _).mpr (F' i).bijective⟩
  let f : A × B →ₗ[K] K := ∑ i, c i • (LinearMap.trace K (V i)).comp
    ((LinearMap.proj i).comp (LinearMap.fst K A B))
  let g : A × B →ₗ[K] K := ∑ i, c' i • (LinearMap.trace K (V' i)).comp
    ((LinearMap.proj i).comp (LinearMap.snd K A B))
  have hf (m : ℕ) : f (a ^ m) = powerTraceSum c F m := by
    unfold f
    rw [LinearMap.sum_apply]
    rfl
  have hg (m : ℕ) : g (a ^ m) = powerTraceSum c' F' m := by
    unfold g
    rw [LinearMap.sum_apply]
    rfl
  rw [← hf, ← hg]
  refine eq_on_powers_of_tail ha f g N ?_ n
  intro m hm
  rw [hf, hg]
  exact h m hm

end Langlands.LinearAlgebra
