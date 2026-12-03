import Langlands.Global.GeneralLinearResidualIntervalScalars
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Filter.Finite

/-! # Cancellation of the cleared permutation sum on equality hyperplanes -/

noncomputable section

open Filter Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {ι : Type*}

/-- Pairs of coordinate labels in the two intervals that have a prescribed
integer difference at the reference point. -/
def intervalCoordinatePairs (A B : Finset ι) (x : ι → ℤ) (d : ℤ) : Finset (ι × ι) :=
  (A.product B).filter fun ij => x ij.1 - x ij.2 = d

private theorem mem_intervalCoordinatePairs {A B : Finset ι} {x : ι → ℤ} {d : ℤ} {p : ι × ι} :
    p ∈ intervalCoordinatePairs A B x d ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ x p.1 - x p.2 = d := by
  simp [intervalCoordinatePairs, and_assoc]

/-- For disjoint label sets and distinct parameters within each interval, the
labels of any two different pairs at a fixed difference are disjoint. -/
theorem intervalCoordinatePairs_disjoint_endpoints {A B : Finset ι} {x : ι → ℤ}
    (hAB : Disjoint A B) (hA : InjOn x A) (hB : InjOn x B) {d : ℤ} {p q : ι × ι}
    (hp : p ∈ intervalCoordinatePairs A B x d) (hq : q ∈ intervalCoordinatePairs A B x d)
    (hne : p ≠ q) : p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  obtain ⟨hpA, hpB, hp'⟩ := mem_intervalCoordinatePairs.mp hp
  obtain ⟨hqA, hqB, hq'⟩ := mem_intervalCoordinatePairs.mp hq
  have hdis := Finset.disjoint_left.mp hAB
  refine ⟨?_, fun he => hdis hpA (he ▸ hqB), fun he => hdis hqA (he ▸ hpB), ?_⟩
  · intro he
    have he' : x p.1 = x q.1 := congrArg x he
    exact hne (Prod.ext he (hB hpB hqB (by omega)))
  · intro he
    have he' : x p.2 = x q.2 := congrArg x he
    exact hne (Prod.ext (hA hpA hqA (by omega)) he)

/-- Passing from coordinate labels to their distinct integer parameters
identifies the pair count with the count for the two integer segments. -/
theorem card_intervalCoordinatePairs {A B : Finset ι} {x : ι → ℤ}
    (hA : InjOn x A) (hB : InjOn x B) {a b c d : ℤ}
    (hAx : A.image x = Finset.Icc a b) (hBx : B.image x = Finset.Icc c d) (t : ℤ) :
    (intervalCoordinatePairs A B x t).card = (intervalDifferencePairs a b c d t).card := by
  apply Finset.card_bij (fun p _ => (x p.1, x p.2))
  · intro p hp
    obtain ⟨hpA, hpB, hdiff⟩ := mem_intervalCoordinatePairs.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hdiff⟩
    · rw [← hAx]
      exact Finset.mem_image_of_mem x hpA
    · rw [← hBx]
      exact Finset.mem_image_of_mem x hpB
  · intro p hp q hq he
    obtain ⟨hpA, hpB, _⟩ := mem_intervalCoordinatePairs.mp hp
    obtain ⟨hqA, hqB, _⟩ := mem_intervalCoordinatePairs.mp hq
    exact Prod.ext (hA hpA hqA (congrArg Prod.fst he)) (hB hpB hqB (congrArg Prod.snd he))
  · intro p hp
    obtain ⟨hp, hdiff⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp
    rw [← hAx] at hpA
    rw [← hBx] at hpB
    obtain ⟨i, hi, hei⟩ := Finset.mem_image.mp hpA
    obtain ⟨j, hj, hej⟩ := Finset.mem_image.mp hpB
    exact ⟨(i, j), mem_intervalCoordinatePairs.mpr ⟨hi, hj, by simpa [hei, hej] using hdiff⟩,
      Prod.ext hei hej⟩

/-- The product of shifted coordinate differences for the specified pairs. -/
def coordinateDifferenceProduct (J : Finset (ι × ι)) (c : ℂ) (z : ι → ℂ) : ℂ :=
  ∏ p ∈ J, (z p.1 - z p.2 - c)

/-- Dilations approaching the identity eventually avoid the zeros of a finite
product of coordinate differences shifted by a nonzero constant. -/
theorem coordinateDifferenceProduct_eventually_ne_zero_smul (J : Finset (ι × ι))
    {c : ℂ} (hc : c ≠ 0) (z : ι → ℂ) :
    ∀ᶠ t : ℂ in 𝓝[≠] (1 : ℂ), coordinateDifferenceProduct J c (t • z) ≠ 0 := by
  have h : ∀ᶠ t : ℂ in 𝓝[≠] (1 : ℂ), ∀ p ∈ J,
      t * (z p.1 - z p.2) - c ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro p _
    by_cases hp : z p.1 - z p.2 = c
    · simp only [hp, ← sub_one_mul]
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero (sub_ne_zero.mpr ht) hc
    · have hcont : Continuous fun t : ℂ => t * (z p.1 - z p.2) - c := by fun_prop
      have h1 : (1 : ℂ) * (z p.1 - z p.2) - c ≠ 0 := by simpa using sub_ne_zero.mpr hp
      exact nhdsWithin_le_nhds ((isOpen_ne_fun hcont continuous_const).mem_nhds h1)
  filter_upwards [h] with t ht
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  simpa only [Pi.smul_apply, smul_eq_mul, mul_sub] using ht p hp

variable [DecidableEq ι]

private theorem sum_eq_zero_of_rightMul_swap {F : Type*} [AddCommGroup F]
    (W : Finset (Equiv.Perm ι)) (f : Equiv.Perm ι → F) {i j : ι} (hij : i ≠ j)
    (hmem : ∀ w ∈ W, w * Equiv.swap i j ∈ W)
    (hneg : ∀ w ∈ W, f (w * Equiv.swap i j) = -f w) : ∑ w ∈ W, f w = 0 := by
  have hswap : Equiv.swap i j ≠ 1 := by
    intro h
    apply hij.symm
    simpa using congrArg (fun w : Equiv.Perm ι => w i) h
  refine Finset.sum_involution (fun w _ => w * Equiv.swap i j) ?_ ?_ hmem ?_
  · intro w hw
    simp [hneg w hw]
  · intro w _ _ he
    exact hswap (mul_left_cancel (he.trans (mul_one w).symm))
  · intro w _
    simp [mul_assoc, Equiv.swap_mul_self]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A continuous cleared permutation sum vanishes at equal coordinates when
right multiplication by the transposition pairs the terms with their negatives
away from the difference-one poles. -/
theorem clearedPermutationSum_eq_zero_of_swap (J₁ : Finset (ι × ι))
    (W : Finset (Equiv.Perm ι)) (term : Equiv.Perm ι → (ι → ℂ) → F)
    {U : Set (ι → ℂ)} (hU : IsOpen U) {H : (ι → ℂ) → F} (hH : ContinuousOn H U)
    (hclear : ∀ z ∈ U, coordinateDifferenceProduct J₁ 1 z ≠ 0 →
      H z = coordinateDifferenceProduct J₁ 1 z • ∑ w ∈ W, term w z)
    {i j : ι} (hij : i ≠ j) (hmem : ∀ w ∈ W, w * Equiv.swap i j ∈ W)
    (hneg : ∀ z ∈ U, z i = z j → coordinateDifferenceProduct J₁ 1 z ≠ 0 →
      ∀ w ∈ W, term (w * Equiv.swap i j) z = -term w z)
    {z : ι → ℂ} (hz : z ∈ U) (hzij : z i = z j) : H z = 0 := by
  let γ (t : ℂ) := t • z
  have hγ : Tendsto γ (𝓝[≠] (1 : ℂ)) (𝓝 z) := by
    have hc : Continuous γ := continuous_id.smul continuous_const
    have ht := hc.continuousAt.tendsto (x := (1 : ℂ))
    simpa [γ] using ht.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hH.continuousAt (hU.mem_nhds hz)).tendsto.comp hγ) tendsto_const_nhds ?_
  filter_upwards [hγ.eventually (hU.mem_nhds hz),
    coordinateDifferenceProduct_eventually_ne_zero_smul J₁ one_ne_zero z] with t ht hreg
  have htij : (γ t) i = (γ t) j := by simp [γ, hzij]
  change H (γ t) = 0
  rw [hclear (γ t) ht hreg,
    sum_eq_zero_of_rightMul_swap W (fun w => term w (γ t)) hij hmem (hneg (γ t) ht htij hreg),
    smul_zero]

end Langlands.Global.GeneralLinearResidual
