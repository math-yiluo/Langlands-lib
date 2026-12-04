import Langlands.Global.GeneralLinearResidualIntervalCancellation
import Langlands.Analysis.SeveralComplex.HolomorphicHyperplaneDivision

/-! # Holomorphic regrouping on an aligned interval slice -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

open Langlands.Analysis.SeveralComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [Fintype ι] [DecidableEq ι] in
/-- In the orientation of the interval calculation, the remaining pole
order is one for linked intervals and zero otherwise. -/
theorem intervalCoordinatePairs_poleOrder
    {A B : Finset ι} {x : ι → ℤ}
    (hA : InjOn x A) (hB : InjOn x B) {a b c d : ℤ}
    (hAx : A.image x = Finset.Icc a b) (hBx : B.image x = Finset.Icc c d) (hcd : c ≤ d) :
    (intervalCoordinatePairs A B x 1).card - (intervalCoordinatePairs A B x 0).card =
      if c < a ∧ a ≤ d + 1 ∧ d + 1 ≤ b then 1 else 0 := by
  rw [card_intervalCoordinatePairs hA hB hAx hBx,
    card_intervalCoordinatePairs hA hB hAx hBx]
  have hl := card_intervalDifferencePairs_zero_lt_one_iff a b c d hcd
  have hd := card_intervalDifferencePairs_one_sub_zero a b c d hcd
  split_ifs with hh
  · have hlt := hl.mpr hh
    split_ifs at hd <;> omega
  · exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => hh (hl.mp h))

set_option maxHeartbeats 1500000 in
/-- On an aligned interval slice the cleared sum is holomorphically
divisible by the equality factors. Restriction leaves at most the single
linked-interval factor. The premises identify the clearing factors of
the ambient Weyl sum and its sign under each equality transposition. -/
theorem exists_regroupedIntervalHolomorphicExtension
    {A B : Finset ι} {x : ι → ℤ}
    (hAB : Disjoint A B) (hA : InjOn x A) (hB : InjOn x B) {a b c d : ℤ}
    (hAx : A.image x = Finset.Icc a b) (hBx : B.image x = Finset.Icc c d) (hcd : c ≤ d)
    {U : Set (ι → ℂ)} (hU : IsOpen U)
    (W : Finset (Equiv.Perm ι)) (term : Equiv.Perm ι → (ι → ℂ) → F)
    {cleared : (ι → ℂ) → F} (hHol : DifferentiableOn ℂ cleared U)
    (hClear : ∀ z ∈ U, coordinateDifferenceProduct (intervalCoordinatePairs A B x 1) 1 z ≠ 0 →
      cleared z = coordinateDifferenceProduct (intervalCoordinatePairs A B x 1) 1 z •
        ∑ w ∈ W, term w z)
    (hStable : ∀ p ∈ intervalCoordinatePairs A B x 0, ∀ w ∈ W,
      w * Equiv.swap p.1 p.2 ∈ W)
    (hSign : ∀ p ∈ intervalCoordinatePairs A B x 0, ∀ z ∈ U, z p.1 = z p.2 →
      coordinateDifferenceProduct (intervalCoordinatePairs A B x 1) 1 z ≠ 0 →
      ∀ w ∈ W, term (w * Equiv.swap p.1 p.2) z = -term w z)
    (z : E → ι → ℂ) (hz : Differentiable ℂ z)
    (q : E → ℂ) (hq : Differentiable ℂ q)
    (hAlign : ∀ (v : E) (j : ℤ) (p : ι × ι), p ∈ intervalCoordinatePairs A B x j →
      z v p.1 - z v p.2 - (j : ℂ) = q v) :
    ∃ G : E → F, DifferentiableOn ℂ G (z ⁻¹' U) ∧
      ∀ v ∈ z ⁻¹' U, q v ≠ 0 →
        (q v ^ (if c < a ∧ a ≤ d + 1 ∧ d + 1 ≤ b then 1 else 0 : ℕ)) •
          (∑ w ∈ W, term w (z v)) = G v := by
  classical
  let Z := intervalCoordinatePairs A B x 0
  let S := intervalCoordinatePairs A B x 1
  let ℓ (p : ι × ι) : (ι → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p.1 -
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p.2
  have hdistinct (p) (hp : p ∈ Z) : p.1 ≠ p.2 := by
    have hp' : p ∈ A.product B := (Finset.mem_filter.mp hp).1
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp'
    exact fun h => (Finset.disjoint_left.mp hAB) hl (h ▸ hr)
  have htest (p) (hp : p ∈ Z) : ℓ p (Pi.single p.1 (1 : ℂ) : ι → ℂ) = 1 := by
    change (Pi.single p.1 (1 : ℂ) : ι → ℂ) p.1 - (Pi.single p.1 (1 : ℂ) : ι → ℂ) p.2 = 1
    simp [(hdistinct p hp).symm]
  have hnz (p) (hp : p ∈ Z) : ℓ p ≠ 0 := by
    intro h
    simpa [h] using htest p hp
  have htangent (p) (hp : p ∈ Z) (r) (hr : r ∈ Z) (hne : p ≠ r) :
      ∃ v, ℓ p v = 1 ∧ ℓ r v = 0 := by
    obtain ⟨h₁, h₂, _, _⟩ := intervalCoordinatePairs_disjoint_endpoints hAB hA hB hp hr hne
    refine ⟨(Pi.single p.1 (1 : ℂ) : ι → ℂ), htest p hp, ?_⟩
    change (Pi.single p.1 (1 : ℂ) : ι → ℂ) r.1 - (Pi.single p.1 (1 : ℂ) : ι → ℂ) r.2 = 0
    simp [h₁.symm, h₂.symm]
  have hzero (p) (hp : p ∈ Z) (y) (hy : y ∈ U) (hEq : ℓ p y = 0) : cleared y = 0 :=
    clearedPermutationSum_eq_zero_of_swap S W term hU hHol.continuousOn hClear
      (hdistinct p hp) (hStable p hp) (hSign p hp) hy (sub_eq_zero.mp hEq)
  obtain ⟨D, hD, hDval⟩ := exists_differentiableOn_smul_eq_of_vanishes_on_hyperplanes Z ℓ (fun _ => 0)
    hU hHol hnz htangent hzero
  let k := S.card - Z.card
  let r := Z.card - S.card
  let G (v : E) := q v ^ r • D (z v)
  have hOrd : k = if c < a ∧ a ≤ d + 1 ∧ d + 1 ≤ b then 1 else 0 :=
    intervalCoordinatePairs_poleOrder hA hB hAx hBx hcd
  refine ⟨G, (hq.differentiableOn.pow r).smul (hD.comp hz.differentiableOn fun _ hv => hv), ?_⟩
  intro v hv hq₀
  have hprod (j : ℤ) : coordinateDifferenceProduct (intervalCoordinatePairs A B x j) (j : ℂ) (z v) =
      q v ^ (intervalCoordinatePairs A B x j).card := by
    unfold coordinateDifferenceProduct
    rw [Finset.prod_congr rfl fun p hp => hAlign v j p hp, Finset.prod_const]
  have hSVal : coordinateDifferenceProduct S 1 (z v) = q v ^ S.card := by
    simpa only [S, Int.cast_one] using hprod 1
  have hZVal : (∏ p ∈ Z, (ℓ p (z v) - 0)) = q v ^ Z.card := by
    change coordinateDifferenceProduct Z 0 (z v) = _
    simpa only [Z, Int.cast_zero] using hprod 0
  have hEq : q v ^ S.card • (∑ w ∈ W, term w (z v)) = q v ^ Z.card • D (z v) := by
    have hn : coordinateDifferenceProduct S 1 (z v) ≠ 0 := by
      rw [hSVal]
      exact pow_ne_zero _ hq₀
    have hH := hClear (z v) hv hn
    rw [hSVal] at hH
    exact hH.symm.trans ((hDval (z v) hv).symm.trans (congrArg (· • D (z v)) hZVal))
  rw [← hOrd]
  have hNatS : min S.card Z.card + k = S.card := by dsimp [k]; omega
  have hNatZ : min S.card Z.card + r = Z.card := by dsimp [r]; omega
  refine (smul_right_injective F (pow_ne_zero (min S.card Z.card) hq₀)) ?_
  change q v ^ min S.card Z.card • (q v ^ k • (∑ w ∈ W, term w (z v))) =
    q v ^ min S.card Z.card • (q v ^ r • D (z v))
  rw [← mul_smul, ← mul_smul, ← pow_add, ← pow_add, hNatS, hNatZ]
  exact hEq

end Langlands.Global.GeneralLinearResidual
