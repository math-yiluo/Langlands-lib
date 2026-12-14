import Langlands.Shimura.Unitary.HarrisClozelMonoidSeparation

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.HarrisClozel

variable {ι κ W : Type*} {H : W → Type*} [∀ x, Monoid (H x)]
  (χ : ι → (x : W) → H x →* ℂ) (ψ : κ → (x : W) → H x →* ℂ)
  (a : ι → ℂ) (b : κ → ℂ)

/-- The two trace sums for all tests on a given finite support, with multiplier `c`. -/
def MomentComparison (T : Finset W) (c : ℂ) : Prop :=
  ∀ f : (x : W) → H x, ∃ z : ℂ,
    HasSum (fun i => a i * ∏ x ∈ T, χ i x (f x)) (c * z) ∧
    HasSum (fun j => b j * ∏ x ∈ T, ψ j x (f x)) z

private theorem pad_product (i : ι) {S T : Finset W} (h : S ⊆ T)
    (f : (x : W) → H x) [DecidableEq W] :
    (∏ x ∈ T, χ i x (if x ∈ S then f x else 1)) = ∏ x ∈ S, χ i x (f x) := by
  refine Eq.trans (Finset.prod_subset h (fun x _ hx => ?_)).symm ?_
  · rw [ite_eq_right hx, map_one]
  · exact Finset.prod_congr rfl fun x hx => by rw [ite_eq_left hx]

variable {χ ψ a b} in
theorem MomentComparison.mono {S T : Finset W} {c : ℂ}
    (ht : MomentComparison χ ψ a b T c) (h : S ⊆ T) : MomentComparison χ ψ a b S c := by
  classical
  intro f
  simpa only [pad_product _ _ h f] using ht (fun x => if x ∈ S then f x else 1)

/-- A nonzero multiplier for each finite support suffices for one common nonzero
multiplier. The values on either side need not be nonzero at the identity. -/
theorem exists_common_moment_multiplier
    (he : ∀ T, ∃ c, c ≠ 0 ∧ MomentComparison χ ψ a b T c) :
    ∃ c, c ≠ 0 ∧ ∀ T, MomentComparison χ ψ a b T c := by
  classical
  by_cases hv : ∀ (T : Finset W) (f : (x : W) → H x),
      HasSum (fun j => b j * ∏ x ∈ T, ψ j x (f x)) 0
  · refine ⟨1, one_ne_zero, fun T f => ?_⟩
    obtain ⟨c, _, hc⟩ := he T
    obtain ⟨z, ha, hb⟩ := hc f
    have hz := hb.unique (hv T f)
    subst z
    exact ⟨0, by simpa only [mul_zero] using ha, hb⟩
  push Not at hv
  obtain ⟨T, f, hf⟩ := hv
  obtain ⟨c, hc, hT⟩ := he T
  obtain ⟨z, ha, hb⟩ := hT f
  have hz : z ≠ 0 := fun h => hf (h ▸ hb)
  refine ⟨c, hc, fun S => ?_⟩
  obtain ⟨d, _, hu⟩ := he (T ∪ S)
  obtain ⟨w, ha', hb'⟩ := hu.mono Finset.subset_union_left f
  have hw := hb.unique hb'
  subst w
  have hcd := mul_right_cancel₀ hz (ha.unique ha')
  rw [hcd]
  exact hu.mono Finset.subset_union_right

/-- An isolated nonzero summand on the first side forces a nonzero summand
with all the same local characters on the second side. -/
theorem exists_matching_summand
    (hb : ∀ (x : W) (h : H x), ∃ C : ℝ, (∀ i, ‖χ i x h‖ ≤ C) ∧ ∀ j, ‖ψ j x h‖ ≤ C)
    (hs : ∀ (x : W) (h : H x), ∃ k : H x,
      (∀ i, χ i x k = starRingEnd ℂ (χ i x h)) ∧ ∀ j, ψ j x k = starRingEnd ℂ (ψ j x h))
    (he : ∀ T, ∃ c, c ≠ 0 ∧ MomentComparison χ ψ a b T c)
    (i₀ : ι) (ha : a i₀ ≠ 0) (hi : ∀ i, (∀ x, χ i x = χ i₀ x) → a i ≠ 0 → i = i₀) :
    ∃ j, b j ≠ 0 ∧ ∀ x, ψ j x = χ i₀ x := by
  classical
  obtain ⟨c, _, hc⟩ := exists_common_moment_multiplier χ ψ a b he
  have hfirst : HasSum (fun i : {i // ∀ x, χ i x = χ i₀ x} => a i) (a i₀) := by
    refine hasSum_single (⟨i₀, fun _ => rfl⟩ : {i // ∀ x, χ i x = χ i₀ x}) ?_
    intro i h
    exact by_contra fun hne => h (Subtype.ext (hi i.1 i.2 hne))
  have hsecond := monoidFibreComparison χ ψ a (fun j => c * b j) hb hs (by
    intro T f
    obtain ⟨z, h₁, h₂⟩ := hc T f
    exact ⟨c * z, h₁, by simpa only [mul_assoc] using h₂.mul_left c⟩) i₀ hfirst
  by_contra hn
  have hzero : (fun j : {j // ∀ x, ψ j x = χ i₀ x} => c * b j) = fun _ => 0 := by
    funext j
    have hj : b j = 0 := by_contra fun h => hn ⟨j, h, j.2⟩
    rw [hj, mul_zero]
  rw [hzero] at hsecond
  exact ha (hsecond.unique hasSum_zero)

end Langlands.Shimura.HarrisClozel
