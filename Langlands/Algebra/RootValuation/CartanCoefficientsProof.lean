import Langlands.Algebra.RootValuation.Coefficients
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Coefficient tests and the cost of positive root orders -/

namespace Langlands.RootValuation

open Module

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  {α : I → V →ₗ[k] k} {w : V ≃ₗ[k] V} {ζ : k} {m : I → ℕ} {L : ℕ}

/-- At degree `j` the vanishing tests involve precisely the orders greater than `j`. -/
theorem mem_lowerSpace_iff {x : V} {j : ℕ} :
    x ∈ lowerSpace α w ζ m j ↔ x ∈ weightSpace w ζ j ∧ ∀ i, j < m i → α i x = 0 := by
  simp only [lowerSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Separate the lower bounds in each degree from nonvanishing at the prescribed orders. -/
theorem mem_cartanStratum_iff {u : ℕ → V} :
    u ∈ cartanStratum α w ζ m ↔
      (∀ j, u j ∈ lowerSpace α w ζ m j) ∧ ∀ i, α i (u (m i)) ≠ 0 := by
  constructor
  · rintro ⟨hu, h⟩
    exact ⟨fun j => mem_lowerSpace_iff.mpr ⟨hu j, fun i hj => (h i).1 j hj⟩, fun i => (h i).2⟩
  · rintro ⟨hu, h⟩
    have hj := fun j => mem_lowerSpace_iff.mp (hu j)
    exact ⟨fun j => (hj j).1, fun i => ⟨fun j hji => (hj j).2 i hji, h i⟩⟩

/-- Two twisted arcs agreeing through every prescribed order pass the same tests. -/
theorem cartanStratum_congr (hL : ∀ i, m i < L) {u v : ℕ → V}
    (hu : u ∈ twistedArcs w ζ) (hv : v ∈ twistedArcs w ζ) (heq : ∀ j < L, u j = v j) :
    u ∈ cartanStratum α w ζ m ↔ v ∈ cartanStratum α w ζ m := by
  simp only [cartanStratum, Set.mem_ofPred_eq, hu, hv, true_and]
  refine forall_congr' fun i => and_congr ?_ ?_
  · refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [heq j (hj.trans (hL i))]
  · rw [heq _ (hL i)]

/-- Once every lower bound has been reached, further coefficients add no cost. -/
theorem linearCost_stable (hL : ∀ i, m i ≤ L) {L' : ℕ} (hLL' : L ≤ L') :
    linearCost α w ζ m L' = linearCost α w ζ m L := by
  symm
  apply Finset.sum_subset (Finset.range_mono hLL')
  intro j _ hj
  have hLj : L ≤ j := le_of_not_gt (mt Finset.mem_range.mpr hj)
  have hspace : lowerSpace α w ζ m j = weightSpace w ζ j := by
    ext x
    rw [mem_lowerSpace_iff]
    exact and_iff_left fun i hi => (hi.not_ge ((hL i).trans hLj)).elim
  rw [hspace, Nat.sub_self]

/-- A positive order realized on an arc forces a dimension loss already in degree zero. -/
theorem one_le_conductor_add_linearCost [FiniteDimensional k V] (hL : 0 < L)
    (hu : (cartanStratum α w ζ m).Nonempty) (hm : ∃ i, 0 < m i) :
    1 ≤ conductor w + linearCost α w ζ m L := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨i, hi⟩ := hm
  have hproper : lowerSpace α w ζ m 0 ≠ ⊤ := by
    intro htop
    have hx : u (m i) ∈ lowerSpace α w ζ m 0 := by
      rw [htop]
      exact Submodule.mem_top
    exact (hu.2 i).2 ((mem_lowerSpace_iff.mp hx).2 i hi)
  have hdim := Submodule.finrank_lt hproper
  have hcost : finrank k (weightSpace w ζ 0) - finrank k (lowerSpace α w ζ m 0) ≤
      linearCost α w ζ m L :=
    Finset.single_le_sum (f := fun j => finrank k (weightSpace w ζ j) -
      finrank k (lowerSpace α w ζ m j)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hL)
  have hzero : weightSpace w ζ 0 = weightSpace w 1 0 := by simp only [weightSpace, pow_zero]
  rw [hzero] at hcost
  unfold conductor
  omega

/-- The coefficient criterion, truncation invariance, stability and strict cost bound. -/
theorem cartanCoefficients : CartanCoefficientsStatement := by
  intro k V I _ _ _ _ α w ζ m L hL
  refine ⟨fun _ => mem_cartanStratum_iff, fun _ hu _ hv => cartanStratum_congr hL hu hv,
    fun _ h => linearCost_stable (fun i => (hL i).le) h, ?_⟩
  rintro hu ⟨i, hi⟩
  exact one_le_conductor_add_linearCost (hi.trans (hL i)) hu ⟨i, hi⟩

end Langlands.RootValuation
