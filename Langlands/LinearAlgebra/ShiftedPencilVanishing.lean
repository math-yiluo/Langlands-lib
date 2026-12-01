import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Vanishing of a graded system with an injective pencil of shift maps

Let `K` be an algebraically closed field and `U k` (`k : ℕ`) finite-dimensional vector spaces
over `K`, with linear maps `A k, B k : U (k + a) → U k` for a fixed shift `a > 0` such that
`A k ∘ B (k + a) = B k ∘ A (k + a)`. If every `A k` is injective for large `k`, and for each
scalar `c` every `B k - c • A k` is injective for large `k` (the bound may depend on `c`),
then `U k = 0` for all large `k`.

Injectivity of `A k` makes the dimensions nonincreasing along each residue class modulo `a`;
they are therefore eventually constant and `A k` is eventually bijective. Call `c` a pencil
eigenvalue at `k` if `B k v = c • A k v` for some `v ≠ 0`. By the commutation relation, a
pencil eigenvalue at `k + a` is one at `k`; where `A k` is bijective, the pencil eigenvalues
at `k` are the eigenvalues of `(A k)⁻¹ ∘ B k`, a finite set, nonempty when `U (k + a) ≠ 0`
because `K` is algebraically closed. So all pencil eigenvalues from some point on lie in a
finite set `Λ`, and past the injectivity bounds for `c ∈ Λ` there are none: `U (k + a) = 0`.
-/

open Module

namespace Langlands.LinearAlgebra.ShiftedPencil

/-- A natural-number sequence that is nonincreasing from `k₀` on is eventually constant. -/
theorem exists_eventually_const_of_antitone {S : ℕ → ℕ} {k₀ : ℕ}
    (hS : ∀ k, k₀ ≤ k → S (k + 1) ≤ S k) :
    ∃ k₁, k₀ ≤ k₁ ∧ ∀ k, k₁ ≤ k → S (k + 1) = S k := by
  classical
  have hex : ∃ m, ∃ k, k₀ ≤ k ∧ S k = m := ⟨S k₀, k₀, le_rfl, rfl⟩
  obtain ⟨k₁, hk₁, hm⟩ := Nat.find_spec hex
  have hmin : ∀ k, k₀ ≤ k → S k₁ ≤ S k := by
    intro k hk
    rw [hm]
    exact Nat.find_min' hex ⟨k, hk, rfl⟩
  have hanti : ∀ k j, k₁ ≤ k → S (k + j) ≤ S k := by
    intro k j hk
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      calc S (k + (j + 1)) = S (k + j + 1) := by rw [Nat.add_succ]
        _ ≤ S (k + j) := hS _ (by omega)
        _ ≤ S k := ih
  have hconst : ∀ k, k₁ ≤ k → S k = S k₁ := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact le_antisymm (hanti k₁ j le_rfl) (hmin _ (by omega))
  exact ⟨k₁, hk₁, fun k hk => by rw [hconst k hk, hconst (k + 1) (by omega)]⟩

/-- If `D (k + a) ≤ D k` from `k₀` on, then `D (k + a) = D k` from some `k₁ ≥ k₀` on. -/
theorem exists_eventually_shift_eq {a : ℕ} {D : ℕ → ℕ} {k₀ : ℕ}
    (hD : ∀ k, k₀ ≤ k → D (k + a) ≤ D k) :
    ∃ k₁, k₀ ≤ k₁ ∧ ∀ k, k₁ ≤ k → D (k + a) = D k := by
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → ℕ, ∀ k, S k = ∑ i ∈ Finset.range a, D (k + i) :=
    ⟨_, fun _ => rfl⟩
  have hshift : ∀ k, S (k + 1) + D k = S k + D (k + a) := by
    intro k
    have h1 := Finset.sum_range_succ (fun i => D (k + i)) a
    have h2 := Finset.sum_range_succ' (fun i => D (k + i)) a
    have h3 : ∑ i ∈ Finset.range a, D (k + (i + 1)) = S (k + 1) := by
      rw [hSdef]
      exact Finset.sum_congr rfl fun i _ => by rw [show k + (i + 1) = k + 1 + i by omega]
    rw [← hSdef k] at h1
    simp only [Nat.add_zero] at h2
    omega
  have hS : ∀ k, k₀ ≤ k → S (k + 1) ≤ S k := by
    intro k hk
    have := hshift k
    have := hD k hk
    omega
  obtain ⟨k₁, hk₀₁, hconst⟩ := exists_eventually_const_of_antitone hS
  exact ⟨k₁, hk₀₁, fun k hk => by have := hshift k; have := hconst k hk; omega⟩

variable {K : Type*} [Field K] {U : ℕ → Type*} [∀ k, AddCommGroup (U k)]
  [∀ k, Module K (U k)] {a : ℕ}

/-- The pencil eigenvalues at `k`: scalars `c` with `B k v = c • A k v` for some `v ≠ 0`. -/
def pencilEigenvalues (A B : ∀ k, U (k + a) →ₗ[K] U k) (k : ℕ) : Set K :=
  {c | ∃ v : U (k + a), v ≠ 0 ∧ B k v = c • A k v}

/-- A pencil eigenvalue at `k + a` is a pencil eigenvalue at `k` when `A (k + a)` is
injective. -/
theorem pencilEigenvalues_shift_subset {A B : ∀ k, U (k + a) →ₗ[K] U k}
    (hcomm : ∀ k, (A k).comp (B (k + a)) = (B k).comp (A (k + a))) {k : ℕ}
    (hinj : Function.Injective (A (k + a))) :
    pencilEigenvalues A B (k + a) ⊆ pencilEigenvalues A B k := by
  rintro c ⟨v, hv, hBv⟩
  refine ⟨A (k + a) v, fun h => hv (hinj (by rw [h, map_zero])), ?_⟩
  have h := LinearMap.congr_fun (hcomm k) v
  simp only [LinearMap.comp_apply] at h
  rw [← h, hBv, map_smul]

/-- Where `A k` is bijective, the pencil eigenvalues at `k` form a finite set. -/
theorem pencilEigenvalues_finite [∀ k, FiniteDimensional K (U k)]
    {A B : ∀ k, U (k + a) →ₗ[K] U k} {k : ℕ} (hbij : Function.Bijective (A k)) :
    (pencilEigenvalues A B k).Finite := by
  let e := LinearEquiv.ofBijective (A k) hbij
  let T : Module.End K (U (k + a)) := e.symm.toLinearMap ∘ₗ B k
  refine T.finite_hasEigenvalue.subset ?_
  rintro c ⟨v, hv, hBv⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv⟩
  rw [Module.End.mem_eigenspace_iff]
  change e.symm (B k v) = c • v
  rw [hBv, ← map_smul]
  exact e.symm_apply_apply (c • v)

/-- Where `A k` is bijective and `U (k + a)` is nonzero, there is a pencil eigenvalue at `k`
(`K` algebraically closed). -/
theorem pencilEigenvalues_nonempty [IsAlgClosed K] [∀ k, FiniteDimensional K (U k)]
    {A B : ∀ k, U (k + a) →ₗ[K] U k} {k : ℕ} (hbij : Function.Bijective (A k))
    [Nontrivial (U (k + a))] :
    (pencilEigenvalues A B k).Nonempty := by
  let e := LinearEquiv.ofBijective (A k) hbij
  let T : Module.End K (U (k + a)) := e.symm.toLinearMap ∘ₗ B k
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨c, v, hv.2, ?_⟩
  have h : e.symm (B k v) = c • v := hv.apply_eq_smul
  have h' := congrArg e h
  rw [e.apply_symm_apply, map_smul] at h'
  exact h'

/-- **Vanishing from an injective pencil.** Let `U k` be finite-dimensional over an
algebraically closed field, with `A k, B k : U (k + a) → U k` (`a > 0`) satisfying
`A k ∘ B (k + a) = B k ∘ A (k + a)`. If `A k` is injective for large `k` and, for every
scalar `c`, `B k - c • A k` is injective for large `k`, then `U k = 0` for large `k`. -/
theorem eventually_subsingleton [IsAlgClosed K] [∀ k, FiniteDimensional K (U k)]
    (ha : 0 < a) (A B : ∀ k, U (k + a) →ₗ[K] U k)
    (hcomm : ∀ k, (A k).comp (B (k + a)) = (B k).comp (A (k + a)))
    (hA : ∃ k₀, ∀ k, k₀ ≤ k → Function.Injective (A k))
    (hB : ∀ c : K, ∃ k₁, ∀ k, k₁ ≤ k → Function.Injective (B k - c • A k)) :
    ∃ k₂, ∀ k, k₂ ≤ k → Subsingleton (U k) := by
  classical
  obtain ⟨k₀, hA⟩ := hA
  have hD : ∀ k, k₀ ≤ k → finrank K (U (k + a)) ≤ finrank K (U k) :=
    fun k hk => LinearMap.finrank_le_finrank_of_injective (hA k hk)
  obtain ⟨k₁, hk₀₁, hDeq⟩ := exists_eventually_shift_eq (D := fun k => finrank K (U k)) hD
  have hbij : ∀ k, k₁ ≤ k → Function.Bijective (A k) := fun k hk =>
    ⟨hA k (by omega),
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hDeq k hk)).1 (hA k (by omega))⟩
  -- all pencil eigenvalues from `k₁` on lie in the finite set `Λ`
  let Λ : Set K := ⋃ r ∈ Finset.range a, pencilEigenvalues A B (k₁ + r)
  have hΛ : Λ.Finite :=
    (Finset.range a).finite_toSet.biUnion fun r _ =>
      pencilEigenvalues_finite (hbij (k₁ + r) (by omega))
  have hsub : ∀ k, k₁ ≤ k → pencilEigenvalues A B k ⊆ Λ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hka : k < k₁ + a
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
        exact Set.subset_biUnion_of_mem (u := fun r => pencilEigenvalues A B (k₁ + r))
          (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + a := ⟨k - a, by omega⟩
        exact (pencilEigenvalues_shift_subset hcomm (hA (j + a) (by omega))).trans
          (ih j (by omega) (by omega))
  -- a uniform injectivity bound over `Λ`
  choose kb hkb using hB
  obtain ⟨k₂, hk₁₂, hk₂⟩ : ∃ k₂, k₁ ≤ k₂ ∧ hΛ.toFinset.sup kb ≤ k₂ :=
    ⟨max k₁ (hΛ.toFinset.sup kb), le_max_left _ _, le_max_right _ _⟩
  refine ⟨k₂ + a, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + a := ⟨k - a, by omega⟩
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  obtain ⟨c, v, hv, hBv⟩ := pencilEigenvalues_nonempty (A := A) (B := B) (hbij j (by omega))
  have hcΛ : c ∈ Λ := hsub j (by omega) ⟨v, hv, hBv⟩
  have hkc : kb c ≤ j := by
    have : kb c ≤ hΛ.toFinset.sup kb := Finset.le_sup (hΛ.mem_toFinset.2 hcΛ)
    omega
  apply hv
  apply hkb c j hkc
  rw [map_zero, LinearMap.sub_apply, LinearMap.smul_apply, hBv, sub_self]

end Langlands.LinearAlgebra.ShiftedPencil
