import Langlands.Algebra.PTorsionHopf.PrimitiveMonomials
import Mathlib.RingTheory.Adjoin.Basic

/-! # Reduced monomials over a coefficient subalgebra -/

noncomputable section

namespace Langlands.Algebra.PTorsionHopf

open Module (finrank)

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {r : ℕ}
  (p : ℕ) [Fact p.Prime] (S : Subalgebra k A) (b : Fin r → A)

private theorem prod_single_pow (i : Fin r) (n : ℕ) :
    ∏ j, b j ^ (Pi.single i n : Fin r → ℕ) j = b i ^ n := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem prod_mem_span_reducedMonomial
    (hp : ∀ i, b i ^ p ∈ S.toSubmodule ⊔ Submodule.span k (Set.range b)) (γ : Fin r → ℕ) :
    (∏ i, b i ^ γ i) ∈ Submodule.span S (Set.range (reducedMonomial p b)) := by
  induction γ using WellFounded.induction (measure (fun δ : Fin r → ℕ => ∑ i, δ i)).wf with
  | h γ ih =>
    by_cases h : ∀ i, γ i < p
    · exact Submodule.subset_span ⟨fun i => ⟨γ i, h i⟩, rfl⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    let η := Function.update γ i (γ i - p)
    have he : γ = η + Pi.single i p := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [η, Nat.sub_add_cancel hi]
      · simp [η, hj]
    have deg (j : Fin r) (n : ℕ) :
        ∑ l, (η + Pi.single j n : Fin r → ℕ) l = (∑ l, η l) + n := by
      simp [Finset.sum_add_distrib, Pi.single_apply]
    rw [he]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_single_pow]
    obtain ⟨a, ha, x, hbi, heq⟩ := Submodule.mem_sup.mp (hp i)
    rw [← heq, mul_add]
    apply Submodule.add_mem
    · have hlt : ∑ l, η l < ∑ l, γ l := by
        rw [show (∑ l, γ l) = (∑ l, η l) + p by rw [he, deg]]
        exact Nat.lt_add_of_pos_right (Fact.out : p.Prime).pos
      rw [mul_comm]
      exact Submodule.smul_mem _ (⟨a, ha⟩ : S) (ih η hlt)
    clear heq
    induction hbi using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hlt : ∑ l, (η + Pi.single j 1 : Fin r → ℕ) l < ∑ l, γ l := by
        rw [deg, he, deg]
        exact Nat.add_lt_add_left (Fact.out : p.Prime).one_lt _
      simpa only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_single_pow, pow_one]
        using ih (η + Pi.single j 1) hlt
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_of_tower_mem _ a hx

/-- Affine linear relations expressing the `p`-th powers in the generators suffice to
reduce every monomial to a linear combination of reduced monomials. -/
theorem relative_adjoin_eq_span_reducedMonomial
    (hp : ∀ i, b i ^ p ∈ S.toSubmodule ⊔ Submodule.span k (Set.range b)) :
    (Algebra.adjoin S (Set.range b)).toSubmodule =
      Submodule.span S (Set.range (reducedMonomial p b)) := by
  apply le_antisymm
  · rw [Algebra.adjoin_eq_span]
    apply Submodule.span_le.mpr
    intro x hx
    have hx' : ∃ γ : Fin r → ℕ, (∏ i, b i ^ γ i) = x := by
      change x ∈ Submonoid.closure (Set.range b) at hx
      induction hx using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact ⟨Pi.single i 1, by rw [prod_single_pow, pow_one]⟩
      | one => exact ⟨0, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨γ, rfl⟩ := hx
        obtain ⟨δ, rfl⟩ := hy
        exact ⟨γ + δ, by simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]⟩
    obtain ⟨γ, rfl⟩ := hx'
    exact prod_mem_span_reducedMonomial p S b hp γ
  · apply Submodule.span_le.mpr
    rintro _ ⟨γ, rfl⟩
    exact Subalgebra.prod_mem _ fun i _ =>
      Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _

/-- The linear combination of reduced monomials with coefficients in `S`,
viewed as a linear map over the ground field. -/
def relativeReducedCombination : ((Fin r → Fin p) → S) →ₗ[k] A :=
  (Fintype.linearCombination S (reducedMonomial p b)).restrictScalars k

theorem relativeReducedCombination_range
    (hp : ∀ i, b i ^ p ∈ S.toSubmodule ⊔ Submodule.span k (Set.range b)) :
    LinearMap.range (relativeReducedCombination p S b) =
      (S ⊔ Algebra.adjoin k (Set.range b)).toSubmodule := by
  have he : (Algebra.adjoin S (Set.range b)).restrictScalars k =
      S ⊔ Algebra.adjoin k (Set.range b) := by
    rw [Algebra.restrictScalars_adjoin, Algebra.adjoin_union, Algebra.adjoin_eq]
  rw [← he]
  ext x
  change x ∈ LinearMap.range (Fintype.linearCombination S (reducedMonomial p b)) ↔
    x ∈ (Algebra.adjoin S (Set.range b)).toSubmodule
  rw [Fintype.range_linearCombination, relative_adjoin_eq_span_reducedMonomial p S b hp]

theorem finite_relative_adjoin [Module.Finite k S]
    (hp : ∀ i, b i ^ p ∈ S.toSubmodule ⊔ Submodule.span k (Set.range b)) :
    Module.Finite k (S ⊔ Algebra.adjoin k (Set.range b) : Subalgebra k A) ∧
      finrank k (S ⊔ Algebra.adjoin k (Set.range b) : Subalgebra k A) ≤ p ^ r * finrank k S := by
  change Module.Finite k (S ⊔ Algebra.adjoin k (Set.range b)).toSubmodule ∧
    finrank k (S ⊔ Algebra.adjoin k (Set.range b)).toSubmodule ≤ _
  rw [← relativeReducedCombination_range p S b hp]
  refine ⟨inferInstance, (LinearMap.finrank_range_le _).trans ?_⟩
  simp [Module.finrank_pi_fintype]

end Langlands.Algebra.PTorsionHopf
