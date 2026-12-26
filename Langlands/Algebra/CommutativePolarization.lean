import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Algebra.Basic

/-! # Polarization of products in a commutative ring -/

noncomputable section

set_option autoImplicit false

open Finset

namespace Langlands.Algebra.Polarization

variable {A : Type*} [CommRing A]

/-- The alternating sum over the subsets containing a given finset: it is `1` when the finset is
everything and `0` otherwise. -/
theorem sum_superset_neg_one_pow {d : ℕ} (R : Finset (Fin d)) :
    ∑ T ∈ univ.filter (fun T : Finset (Fin d) => R ⊆ T), (-1 : A) ^ (d - T.card) =
      if R = univ then 1 else 0 := by
  have hbij : ∑ T ∈ univ.filter (fun T : Finset (Fin d) => R ⊆ T), (-1 : A) ^ (d - T.card) =
      ∑ u ∈ Rᶜ.powerset, (-1 : A) ^ u.card := by
    refine Finset.sum_nbij' (fun T => Tᶜ) (fun u => uᶜ) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      simpa [mem_powerset] using compl_subset_compl.mpr hT
    · intro u hu
      simp only [mem_powerset] at hu
      simpa [mem_filter] using compl_subset_compl.mpr hu
    · intro T _
      simp
    · intro u _
      simp
    · intro T _
      simp [card_compl]
  rw [hbij]
  have hint := Finset.sum_powerset_neg_one_pow_card (x := Rᶜ)
  have hcast := congrArg (fun z : ℤ => (z : A)) hint
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one] at hcast
  rw [hcast]
  by_cases h : R = univ
  · subst h
    simp
  · have h' : Rᶜ ≠ ∅ := by rwa [Ne, compl_eq_empty_iff]
    simp [h, h']

/-- **Polarization.** For `x₁, …, x_d` in a commutative ring,
`∑_{T ⊆ {1,…,d}} (-1)^{d-|T|} (∑_{i∈T} xᵢ)^d = d! · x₁ ⋯ x_d`. -/
theorem sum_neg_one_pow_mul_sum_pow (d : ℕ) (x : Fin d → A) :
    ∑ T : Finset (Fin d), (-1 : A) ^ (d - T.card) * (∑ i ∈ T, x i) ^ d =
      (d.factorial : A) * ∏ i, x i := by
  -- expand each power as a sum over maps `Fin d → T`
  have hexp : ∀ T : Finset (Fin d), (∑ i ∈ T, x i) ^ d =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin d => T), ∏ k, x (p k) := by
    intro T
    rw [← Finset.prod_univ_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := (univ : Finset (Fin d → Fin d)))
    (s' := fun p => univ.filter (fun T : Finset (Fin d) => univ.image p ⊆ T))]
  swap
  · intro T p
    simp only [mem_univ, true_and, Fintype.mem_piFinset, mem_filter, and_true]
    constructor
    · intro h i hi
      obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      exact h k
    · intro h k
      exact h (mem_image_of_mem p (mem_univ k))
  simp_rw [← Finset.sum_mul, sum_superset_neg_one_pow, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have himage : univ.filter (fun p : Fin d → Fin d => univ.image p = univ) =
      (univ : Finset (Equiv.Perm (Fin d))).image (fun e : Equiv.Perm (Fin d) => (⇑e : Fin d → Fin d)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      have hsurj : Function.Surjective p := by
        intro i
        have hi : i ∈ univ.image p := by rw [h]; exact mem_univ i
        obtain ⟨k, -, hk⟩ := mem_image.mp hi
        exact ⟨k, hk⟩
      have hbij : Function.Bijective p :=
        ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      exact ⟨Equiv.ofBijective p hbij, rfl⟩
    · rintro ⟨e, rfl⟩
      ext i
      simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨e.symm i, by simp⟩
  rw [himage, Finset.sum_image (fun e _ e' _ h => Equiv.ext (fun i => congrFun h i))]
  simp_rw [Equiv.prod_comp]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- In a commutative algebra over a field of characteristic zero, a product of `d` values of a
linear map lies in the span of the `d`th powers of its values. -/
theorem prod_mem_span_pow {K : Type*} [Field K] [CharZero K] [Algebra K A]
    {V : Type*} [AddCommGroup V] [Module K V] (f : V →ₗ[K] A) (d : ℕ) (v : Fin d → V) :
    ∏ i, f (v i) ∈ Submodule.span K (Set.range fun y : V => f y ^ d) := by
  have hpol := sum_neg_one_pow_mul_sum_pow d (fun i => f (v i))
  have hfac : (d.factorial : K) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  have heq : ∏ i, f (v i) = (d.factorial : K)⁻¹ •
      ∑ T : Finset (Fin d), (-1 : A) ^ (d - T.card) * (∑ i ∈ T, f (v i)) ^ d := by
    rw [hpol, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hfac,
      one_smul]
  rw [heq]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun T _ => ?_)
  have hT : (∑ i ∈ T, f (v i)) ^ d = f (∑ i ∈ T, v i) ^ d := by rw [map_sum]
  rw [hT]
  rcases neg_one_pow_eq_or A (d - T.card) with h | h
  · rw [h, one_mul]
    exact Submodule.subset_span ⟨_, rfl⟩
  · rw [h, neg_one_mul]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨_, rfl⟩)

end Langlands.Algebra.Polarization
