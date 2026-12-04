import Langlands.Analysis.SeveralComplex.HolomorphicHyperplaneDivision
import Langlands.Global.GeneralLinearResidualIntervalCancellation

/-! # Restriction of the cleared permutation sum to the interval plane -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {ι : Type*}

/-- The extra clearing power after the equality factors and pole factors
have been restricted to the common centre difference. -/
def intervalPairClearingPower (A B : Finset ι) (x : ι → ℤ) : ℕ :=
  (intervalCoordinatePairs A B x 1).card - (intervalCoordinatePairs A B x 0).card

/-- The extra power is exactly one for the precedence orientation of linked
segments, and zero otherwise. -/
theorem intervalPairClearingPower_eq {A B : Finset ι} {x : ι → ℤ}
    (hA : InjOn x A) (hB : InjOn x B) {a b c d : ℤ} (hcd : c ≤ d)
    (hAx : A.image x = Finset.Icc a b) (hBx : B.image x = Finset.Icc c d) :
    intervalPairClearingPower A B x = if c < a ∧ a ≤ d + 1 ∧ d + 1 ≤ b then 1 else 0 := by
  have h := card_intervalDifferencePairs_one_sub_zero a b c d hcd
  rw [intervalPairClearingPower, card_intervalCoordinatePairs hA hB hAx hBx 1,
    card_intervalCoordinatePairs hA hB hAx hBx 0]
  simp only [Finset.mem_Icc] at h
  split_ifs at h ⊢ <;> omega

private theorem coordinateDifferenceProduct_eq_pow {A B : Finset ι} {x : ι → ℤ}
    {z : ι → ℂ} {δ : ℂ} (hδ : ∀ i ∈ A, ∀ j ∈ B, z i - z j = ((x i - x j : ℤ) : ℂ) + δ)
    (t : ℤ) :
    coordinateDifferenceProduct (intervalCoordinatePairs A B x t) (t : ℂ) z =
      δ ^ (intervalCoordinatePairs A B x t).card := by
  unfold coordinateDifferenceProduct
  calc
    _ = ∏ _p ∈ intervalCoordinatePairs A B x t, δ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      simp only [intervalCoordinatePairs, Finset.mem_filter] at hp
      obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp.1
      rw [hδ p.1 hpA p.2 hpB, hp.2, add_sub_cancel_left]
    _ = _ := Finset.prod_const _

variable [Fintype ι] [DecidableEq ι]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- On a translated interval slice, the remaining possible pole of the
permutation sum is cleared by the centre difference to the excess power. -/
theorem exists_differentiableOn_intervalRestriction {A B : Finset ι} {x : ι → ℤ}
    (hAB : Disjoint A B) (hA : InjOn x A) (hB : InjOn x B)
    (W : Finset (Equiv.Perm ι)) (term : Equiv.Perm ι → (ι → ℂ) → F)
    {U : Set (ι → ℂ)} (hU : IsOpen U) {H : (ι → ℂ) → F} (hH : DifferentiableOn ℂ H U)
    (hclear : ∀ z ∈ U, coordinateDifferenceProduct (intervalCoordinatePairs A B x 1) 1 z ≠ 0 →
      H z = coordinateDifferenceProduct (intervalCoordinatePairs A B x 1) 1 z •
        ∑ w ∈ W, term w z)
    (hmem : ∀ p ∈ intervalCoordinatePairs A B x 0, ∀ w ∈ W, w * Equiv.swap p.1 p.2 ∈ W)
    (hneg : ∀ p ∈ intervalCoordinatePairs A B x 0, ∀ z ∈ U, z p.1 = z p.2 →
      coordinateDifferenceProduct (intervalCoordinatePairs A B x 1) 1 z ≠ 0 →
      ∀ w ∈ W, term (w * Equiv.swap p.1 p.2) z = -term w z)
    {V : Set E} {γ : E → ι → ℂ} {δ : E → ℂ} (hγ : DifferentiableOn ℂ γ V)
    (hγU : MapsTo γ V U) (hδ : DifferentiableOn ℂ δ V)
    (htranslate : ∀ s ∈ V, ∀ i ∈ A, ∀ j ∈ B,
      γ s i - γ s j = ((x i - x j : ℤ) : ℂ) + δ s) :
    ∃ G : E → F, DifferentiableOn ℂ G V ∧
      ∀ s ∈ V, δ s ≠ 0 →
        G s = δ s ^ intervalPairClearingPower A B x • ∑ w ∈ W, term w (γ s) := by
  let J₀ := intervalCoordinatePairs A B x 0
  let J₁ := intervalCoordinatePairs A B x 1
  let ℓ (p : ι × ι) : (ι → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p.1 -
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p.2
  have hpne (p : ι × ι) (hp : p ∈ J₀) : p.1 ≠ p.2 := by
    change p ∈ intervalCoordinatePairs A B x 0 at hp
    simp only [intervalCoordinatePairs, Finset.mem_filter] at hp
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp.1
    intro he
    exact Finset.disjoint_left.mp hAB hpA (he ▸ hpB)
  have hnorm (p : ι × ι) (hp : p ∈ J₀) : ℓ p (Pi.single p.1 1) = 1 := by
    simp [ℓ, (hpne p hp).symm]
  have hne (p : ι × ι) (hp : p ∈ J₀) : ℓ p ≠ 0 := by
    intro he
    simpa [he] using hnorm p hp
  have htangent (p : ι × ι) (hp : p ∈ J₀) (q : ι × ι) (hq : q ∈ J₀) (hne : p ≠ q) :
      ∃ v, ℓ p v = 1 ∧ ℓ q v = 0 := by
    obtain ⟨h₁, h₂, _, _⟩ := intervalCoordinatePairs_disjoint_endpoints hAB hA hB hp hq hne
    exact ⟨Pi.single p.1 1, hnorm p hp, by simp [ℓ, h₁.symm, h₂.symm]⟩
  have hzero (p : ι × ι) (hp : p ∈ J₀) (z : ι → ℂ) (hz : z ∈ U) (hpz : ℓ p z = 0) :
      H z = 0 :=
    clearedPermutationSum_eq_zero_of_swap J₁ W term hU hH.continuousOn hclear
      (hpne p hp) (hmem p hp) (hneg p hp) hz (sub_eq_zero.mp hpz)
  obtain ⟨D, hD, hD_eq⟩ :=
    Langlands.Analysis.SeveralComplex.exists_differentiableOn_smul_eq_of_vanishes_on_hyperplanes
      J₀ ℓ (fun _ => 0) hU hH hne htangent hzero
  let a := J₀.card
  let b := J₁.card
  let G (s : E) := δ s ^ (a - b) • D (γ s)
  refine ⟨G, (hδ.pow _).smul (hD.comp hγ hγU), fun s hs hδs => ?_⟩
  have h₀ : coordinateDifferenceProduct J₀ 0 (γ s) = δ s ^ a := by
    simpa using coordinateDifferenceProduct_eq_pow (htranslate s hs) 0
  have h₁ : coordinateDifferenceProduct J₁ 1 (γ s) = δ s ^ b := by
    simpa using coordinateDifferenceProduct_eq_pow (htranslate s hs) 1
  have hreg : coordinateDifferenceProduct J₁ 1 (γ s) ≠ 0 := h₁ ▸ pow_ne_zero b hδs
  have h₀D : coordinateDifferenceProduct J₀ 0 (γ s) • D (γ s) = H (γ s) :=
    hD_eq (γ s) (hγU hs)
  have hmatch : δ s ^ a • D (γ s) = δ s ^ b • ∑ w ∈ W, term w (γ s) := by
    rw [← h₀, h₀D, hclear (γ s) (hγU hs) hreg, h₁]
  change G s = δ s ^ (b - a) • ∑ w ∈ W, term w (γ s)
  apply smul_right_injective F (pow_ne_zero b hδs)
  calc
    _ = δ s ^ (b - a) • (δ s ^ a • D (γ s)) := by
      simp only [G, smul_smul, ← pow_add]
      rw [show b + (a - b) = b - a + a by omega]
    _ = _ := by
      rw [hmatch, smul_comm]

end Langlands.Global.GeneralLinearResidual
