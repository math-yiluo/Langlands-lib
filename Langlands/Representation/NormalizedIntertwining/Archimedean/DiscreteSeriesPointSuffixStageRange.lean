import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixEndpointRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixInternalImage

/-! # Range propagation for suffix extraction -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private position_prefix_lt outside_prefix_old_eq_before from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixReversal
open private suffixInsertion_intervalExchangeOrder SuffixFinalRangeComparison from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixFinalRange
open private normalizedValue_comp_apply_of_perm_eq normalizedValue_postcompose_range from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointBandSegmentExchange
open private normalizedValue_surjective_of_equalInversionsAt from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixInternalImage
open private segmentSuffixEntries_step segmentSuffixEntry_re from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixChain

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- In the suffix range invariant, the extraction and reversal both have regular
normalized values with the same image in the ambient space of functions. -/
def DiscreteSeriesSuffixRangeAt {N : ℕ} {B : BlockShape N} (S : ParameterSystem F)
    (a : Fˣ) (π : Blocks F B) (t : Fin B.length → ℂ) (w R : Equiv.Perm (Fin B.length)) : Prop :=
  let pre := R * w
  let πpre := permutedBlocks pre π
  let tpre := permutedParameter (B := B) pre t
  ∃ A, IsNormalizedValue S a w π t A ∧
    ∃ V, IsNormalizedValue S a (B := permutedShape B pre) R πpre tpre V ∧
      inducedFunctionRange A = inducedFunctionRange V

private theorem reverseInterval_mul_self {r : ℕ} (start len : ℕ) (h : start + len ≤ r) :
    reverseInterval start len h * reverseInterval start len h = 1 :=
  mul_inv_cancel (reverseInterval start len h)

private theorem prefix_equal_at_unreversed_suffix {N : ℕ} {B : BlockShape N}
    (t : Fin B.length → ℂ) (head : Fin B.length) (chosen : Finset (Fin B.length))
    (ht : Antitone fun i => (t i).re) :
    let d := segmentSuffixCut (fun i => (t i).re) (t head).re
    let old := segmentSuffixPosition d chosen
    let before := segmentSuffixInsertionPosition false d chosen head
    let U := before * old⁻¹
    ∀ h : d + chosen.card ≤ B.length,
      let R := reverseInterval d chosen.card h
      permutedParameter (B := B) (R * old) t ∈ equalInversionCone U := by
  intro d old before U h R
  have hd : d ≤ B.length := by omega
  have hhead : head.val < d := (lt_segmentSuffixCut_iff ht).mpr le_rfl
  have hfix (j : Fin B.length) (hj : d ≤ j.val) : U j = j := by
    obtain ⟨p, rfl⟩ := before.surjective j
    have hp : d ≤ p.val :=
      le_of_not_gt (fun hp => (not_lt_of_ge hj) ((position_prefix_lt (chosen := chosen) hd hhead p).mpr hp))
    have he : old p = before p := outside_prefix_old_eq_before hhead hp
    change before (old⁻¹ (before p)) = before p
    rw [← he, Equiv.Perm.inv_def, Equiv.symm_apply_apply, he]
  have hpreserve (j : Fin B.length) (hj : j.val < d) : (U j).val < d := by
    by_contra! hUj
    have he : U j = j := U.injective (hfix (U j) hUj)
    exact (not_le_of_gt hj) (by simpa only [he] using hUj)
  rintro ⟨p, q⟩ hpq
  have ⟨hpq', hUqp⟩ := (mem_permutationInversions_iff _ _ _).mp hpq
  have hq : q.val < d := by
    by_contra! hq
    rw [hfix q hq] at hUqp
    by_cases hp : p.val < d
    · have hlt : q.val < (U p).val := hUqp
      have := hpreserve p hp
      omega
    · rw [hfix p (le_of_not_gt hp)] at hUqp
      exact (not_lt_of_ge hpq'.le) hUqp
  have hp : p.val < d := (show p.val < q.val from hpq').trans hq
  have hR (j : Fin B.length) (hj : j.val < d) : R⁻¹ j = j := by
    apply Fin.ext
    change (reverseInterval d chosen.card h j).val = j.val
    rw [reverseInterval_apply_val, ite_eq_right (by omega)]
  have hinv : (old (old⁻¹ p), old (old⁻¹ q)) ∈ permutationInversions B.length U := by
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hpq
  have he := segmentSuffixInsertion_prefix_equal ht head chosen (old⁻¹ p) (old⁻¹ q) hinv
  change (t (old⁻¹ (R⁻¹ p)) - t (old⁻¹ (R⁻¹ q))).re = 0
  rw [hR p hp, hR q hq, Complex.sub_re, sub_eq_zero]
  exact he

private theorem normalizedValue_of_sourcePermutation_eq {N : ℕ} {B : BlockShape N}
    {a : Fˣ} {π : Blocks F B} {t : Fin B.length → ℂ}
    {p q w : Equiv.Perm (Fin B.length)} (hpq : p = q)
    {D : InducedMap (permutedBlocks p π) (permutedParameter p t)
      (permutedBlocks (B := permutedShape B p) w (permutedBlocks p π))
      (permutedParameter (B := permutedShape B p) w (permutedParameter p t))}
    (hD : IsNormalizedValue S a (B := permutedShape B p) w (permutedBlocks p π)
      (permutedParameter p t) D) :
    ∃ E, IsNormalizedValue S a (B := permutedShape B q) w (permutedBlocks q π)
      (permutedParameter q t) E ∧ inducedFunctionRange E = inducedFunctionRange D := by
  subst q
  exact ⟨D, hD, rfl⟩

set_option maxHeartbeats 4000000 in
private theorem suffixRangeAt_of_comparison (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    {t : Fin B.length → ℂ} {old R next H U P W τ R' : Equiv.Perm (Fin B.length)}
    (hOldPre : R * (R * old) = old) (hHOld : H * old = next)
    (hprod : (τ * W) * U = H * R) (hP : U * (R * old) = P) (hNextPre : τ * P = R' * next)
    (hHInv : ∀ p ∈ permutationInversions B.length H,
      0 ≤ (permutedParameter (B := B) old t p.1 - permutedParameter (B := B) old t p.2).re)
    (hNextInv : ∀ p ∈ permutationInversions B.length next, 0 ≤ (t p.1 - t p.2).re)
    (hCompInv : ∀ p ∈ permutationInversions B.length (H * R),
      0 ≤ (permutedParameter (B := B) (R * old) t p.1 - permutedParameter (B := B) (R * old) t p.2).re)
    (hEq : permutedParameter (B := B) (R * old) t ∈ equalInversionCone U)
    (hOld : DiscreteSeriesSuffixRangeAt S a π t old R) :
    let BP := permutedShape B P
    let πP := permutedBlocks P π
    let tP := permutedParameter (B := B) P t
    let BQ := permutedShape BP τ
    let πQ := permutedBlocks (B := BP) τ πP
    let tQ := permutedParameter (B := BP) τ tP
    ∀ {G : InducedMap (B := BP) πP tP (permutedBlocks (B := BP) (τ * W) πP)
        (permutedParameter (B := BP) (τ * W) tP)}
      {V' : InducedMap (B := BQ) πQ tQ (permutedBlocks (B := BQ) R' πQ)
        (permutedParameter (B := BQ) R' tQ)},
      IsNormalizedValue S a (B := BP) (τ * W) πP tP G →
      IsNormalizedValue S a (B := BQ) R' πQ tQ V' →
      inducedFunctionRange (B := BP) (π := πP) (x := tP) G =
        inducedFunctionRange (B := BQ) (π := πQ) (x := tQ) V' →
      DiscreteSeriesSuffixRangeAt S a π t next R' := by
  intro BP πP tP BQ πQ tQ G V' hG hV' hGV
  obtain ⟨A, hA, V, hV, hAV⟩ := hOld
  let oldPre := R * old
  let B₀ := permutedShape B oldPre
  let π₀ := permutedBlocks oldPre π
  let t₀ := permutedParameter (B := B) oldPre t
  have hπ₀ (p : Fin B₀.length) := hπ (oldPre⁻¹ p)
  let regular {C : BlockShape N} := exists_normalizedValue_of_nonnegativeInversions hH (B := C) a
  obtain ⟨D, hD⟩ := regular (permutedBlocks old π) (fun p => hπ (old⁻¹ p)) H
    (permutedParameter (B := B) old t) hHInv
  obtain ⟨A', hA'⟩ := regular π hπ next t hNextInv
  obtain ⟨D₀, hD₀, hmiddle⟩ := normalizedValue_postcompose_range (π := π) (t := t) hOldPre
    V.val A.val hD hAV.symm
  obtain ⟨K, hK⟩ := regular π₀ hπ₀ (H * R) t₀ hCompInv
  obtain ⟨L, hL⟩ := regular π₀ hπ₀ U t₀ (fun p hp => (hEq p hp).ge)
  have hOnto := normalizedValue_surjective_of_equalInversionsAt (a := a) (B := B₀) (π := π₀) hC hH
    hπ₀ hEq hL
  obtain ⟨G₀, hG₀, hRangeG⟩ := normalizedValue_of_sourcePermutation_eq (π := π) (t := t) hP.symm hG
  have hNew (f : inducedKFinite π t) : (A'.val f : GeneralLinear N F → ℂ) = D.val (A.val f) :=
    normalizedValue_comp_apply_of_perm_eq (B := B) (π := π) (t := t)
      (u := old) (v := H) (w := next) (A := A) (D := D) (E := A')
      hHOld (hC a N B π hπ old H) hA hD hA' f
  have hOldProduct (f : inducedKFinite π₀ t₀) :
      (K.val f : GeneralLinear N F → ℂ) = D₀.val (V.val f) :=
    normalizedValue_comp_apply_of_perm_eq (B := B₀) (π := π₀) (t := t₀)
      (u := R) (v := H) (w := H * R) (A := V) (D := D₀) (E := K)
      rfl (hC a N B₀ π₀ hπ₀ R H) hV hD₀ hK f
  have hPrefixProduct (f : inducedKFinite π₀ t₀) :
      (K.val f : GeneralLinear N F → ℂ) = G₀.val (L.val f) :=
    normalizedValue_comp_apply_of_perm_eq (B := B₀) (π := π₀) (t := t₀)
      (u := U) (v := τ * W) (w := H * R) (A := L) (D := G₀) (E := K)
      hprod (hC a N B₀ π₀ hπ₀ U (τ * W)) hL hG₀ hK f
  obtain ⟨V'', hV'', hRangeV⟩ := normalizedValue_of_sourcePermutation_eq (π := π) (t := t) hNextPre hV'
  refine ⟨A', hA', V'', hV'', ?_⟩
  calc
    inducedFunctionRange A' = Set.range (fun f : inducedKFinite π t => (D.val (A.val f) : GeneralLinear N F → ℂ)) :=
      congrArg Set.range (funext hNew)
    _ = Set.range (fun f : inducedKFinite π₀ t₀ => (D₀.val (V.val f) : GeneralLinear N F → ℂ)) :=
      hmiddle.symm
    _ = inducedFunctionRange K := congrArg Set.range (funext hOldProduct).symm
    _ = Set.range (fun f : inducedKFinite π₀ t₀ => (G₀.val (L.val f) : GeneralLinear N F → ℂ)) :=
      congrArg Set.range (funext hPrefixProduct)
    _ = inducedFunctionRange G₀ := hOnto.range_comp (fun f => (G₀.val f : GeneralLinear N F → ℂ))
    _ = inducedFunctionRange G := hRangeG
    _ = inducedFunctionRange V' := hGV
    _ = inducedFunctionRange V'' := hRangeV.symm

set_option maxHeartbeats 4000000 in
private theorem suffixRangeAt_of_finalComparison (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    {t : Fin B.length → ℂ} {old R next H U P τ : Equiv.Perm (Fin B.length)}
    {start left right : ℕ} (h : start + left + right ≤ B.length)
    (hOldPre : R * (R * old) = old) (hHOld : H * old = next) (hP : U * (R * old) = P)
    (hHInv : ∀ p ∈ permutationInversions B.length H,
      0 ≤ (permutedParameter (B := B) old t p.1 - permutedParameter (B := B) old t p.2).re)
    (hNextInv : ∀ p ∈ permutationInversions B.length next, 0 ≤ (t p.1 - t p.2).re)
    (hCompInv : ∀ p ∈ permutationInversions B.length (H * R),
      0 ≤ (permutedParameter (B := B) (R * old) t p.1 - permutedParameter (B := B) (R * old) t p.2).re)
    (hEq : permutedParameter (B := B) (R * old) t ∈ equalInversionCone U)
    (hOld : DiscreteSeriesSuffixRangeAt S a π t old R) :
    let W := reverseInterval (start + left) right h
    let R' := reverseInterval start right (by omega : start + right ≤ B.length)
    let BP := permutedShape B P
    let πP := permutedBlocks (B := B) P π
    let tP := permutedParameter (B := B) P t
    (τ * W) * U = H * R → τ * P = R' * next →
    BandSegmentLocalRangeAt S a (B := BP) πP start left right h tP →
    SuffixFinalRangeComparison S a (B := BP) πP tP start left right h τ →
    DiscreteSeriesSuffixRangeAt S a π t next R' := by
  intro W R' BP πP tP hprod hNextPre hlocal hcompare
  obtain ⟨Q, hQ, hs⟩ := hcompare.1
  let G := Q.value tP
  have hG : IsNormalizedValue S a (B := BP) (τ * W) πP tP G := ⟨Q, hQ, hs, rfl⟩
  obtain ⟨Q', hQ', hs'⟩ := hcompare.2.1
  let tQ := permutedParameter (B := BP) τ tP
  let V' := Q'.value tQ
  have hV' : IsNormalizedValue S a (B := permutedShape BP τ) R' (permutedBlocks (B := BP) τ πP) tQ V' :=
    ⟨Q', hQ', hs', rfl⟩
  exact suffixRangeAt_of_comparison hC hH (B := B) (π := π) hπ (t := t)
    (old := old) (R := R) (next := next) (H := H) (U := U) (P := P) (W := W) (τ := τ) (R' := R')
    hOldPre hHOld hprod hP hNextPre hHInv hNextInv hCompInv hEq hOld
    (G := G) (V' := V') hG hV' (hcompare.2.2 hlocal G V' hG hV')

set_option maxHeartbeats 4500000 in
private theorem suffixRangeAt_of_exchange (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    (t : Fin B.length → ℂ) (head : Fin B.length) (chosen : Finset (Fin B.length)) :
    let level := fun i => (t i).re
    Antitone level → (∀ j ∈ chosen, level j < level head) →
    let c := segmentSuffixCut level (level head + 1)
    let d := segmentSuffixCut level (level head)
    let old := segmentSuffixPosition d chosen
    let after := segmentSuffixInsertionPosition true d chosen head
    let next := segmentSuffixPosition c (insert head chosen)
    ∀ (h₀ : d + chosen.card ≤ B.length)
      (h₁ : c + (d - 1 - c) + (chosen.card + 1) ≤ B.length),
      let R := reverseInterval d chosen.card h₀
      let W := reverseInterval (c + (d - 1 - c)) (chosen.card + 1) h₁
      let P := W * after
      let τ := next * after⁻¹
      let R' := reverseInterval c (chosen.card + 1) (by omega : c + (chosen.card + 1) ≤ B.length)
      DiscreteSeriesSuffixRangeAt S a π t old R →
      BandSegmentLocalRangeAt S a (B := permutedShape B P) (permutedBlocks P π)
        c (d - 1 - c) (chosen.card + 1) h₁ (permutedParameter P t) →
      SuffixFinalRangeComparison S a (B := permutedShape B P) (permutedBlocks P π)
        (permutedParameter P t) c (d - 1 - c) (chosen.card + 1) h₁ τ →
      DiscreteSeriesSuffixRangeAt S a π t next R' := by
  intro level ht hchosen c d old after next h₀ h₁ R W P τ R' hOld hlocal hcompare
  let before := segmentSuffixInsertionPosition false d chosen head
  let U := before * old⁻¹
  let oldPre := R * old
  let H := next * old⁻¹
  let B₀ := permutedShape B oldPre
  let t₀ := permutedParameter (B := B) oldPre t
  let BP := permutedShape B P
  let tP := permutedParameter (B := B) P t
  have hc : c ≤ head.val := by
    apply le_of_not_gt
    intro hh
    have := (lt_segmentSuffixCut_iff ht).mp hh
    linarith
  have hh : head.val < d := (lt_segmentSuffixCut_iff ht).mpr le_rfl
  have hpositions (j : Fin B.length) (hj : j ∈ chosen) : d ≤ j.val :=
    le_of_not_gt fun hj' => (not_le_of_gt (hchosen j hj)) ((lt_segmentSuffixCut_iff ht).mp hj')
  have hstart : c + (d - 1 - c) = d - 1 := by omega
  obtain ⟨hb, _, hcomm, hafter⟩ := discreteSeriesSuffixReversal B.length d chosen head hh (by omega) hpositions
  change U * R = R * U at hcomm
  have hW : W = reverseInterval (d - 1) (chosen.card + 1) (by omega) := by
    unfold W
    congr 1
  rw [← hW] at hafter
  change after = W * R * before at hafter
  have hRR : R * R = 1 := reverseInterval_mul_self d chosen.card h₀
  have hWW : W * W = 1 := reverseInterval_mul_self _ _ h₁
  have hOldPre : R * oldPre = old := by
    change R * (R * old) = old
    rw [← mul_assoc, hRR, one_mul]
  have hUold : U * old = before := by simp [U, mul_assoc]
  have hP : U * oldPre = P := by
    calc
      U * (R * old) = R * (U * old) := by rw [← mul_assoc, hcomm, mul_assoc]
      _ = W * after := by rw [hUold, hafter, ← mul_assoc W, ← mul_assoc W, hWW, one_mul]
  have hHOld : H * old = next := by simp [H, mul_assoc]
  have hτAfter : τ * after = next := by simp [τ, mul_assoc]
  have hτWP : τ * W * P = next := by
    change τ * W * (W * after) = next
    rw [mul_assoc τ, ← mul_assoc W, hWW, one_mul, hτAfter]
  have hprod : (τ * W) * U = H * R := by
    apply mul_right_cancel (b := oldPre)
    rw [mul_assoc, hP, hτWP, mul_assoc, hOldPre, hHOld]
  obtain ⟨h, hτ, _⟩ := discreteSeriesSuffixExchange B.length level head chosen ht hchosen
  let exchange := exchangeAdjacentIntervals c (d - 1 - c) (chosen.card + 1) h₁
  have hτeq : τ = exchange := hτ
  have hNextPre : τ * P = R' * next := by
    have hrev : R' * exchange = exchange * W := exchangeAdjacentIntervals_reversal _ _ _ h₁
    change τ * (W * after) = R' * next
    rw [← mul_assoc, hτeq, ← hrev, mul_assoc, ← hτeq, hτAfter]
  have hEq : t₀ ∈ equalInversionCone U := prefix_equal_at_unreversed_suffix t head chosen ht h₀
  have hOrder : IntervalExchangeOrder c (d - 1 - c) (chosen.card + 1) tP :=
    suffixInsertion_intervalExchangeOrder t head chosen ht hchosen h₁
  obtain ⟨hWInv, _, hExInv, _⟩ := intervalExchange_inversion_nonneg (B := BP)
    c (d - 1 - c) (chosen.card + 1) h₁ tP hOrder
  have hFinalInv : ∀ p ∈ permutationInversions BP.length (τ * W),
      0 ≤ (tP p.1 - tP p.2).re := by
    rw [hτeq]
    exact inversion_real_nonneg_mul (B := BP) W exchange tP hWInv hExInv
  have hFinalInv' : ∀ p ∈ permutationInversions B₀.length (τ * W),
      0 ≤ (permutedParameter (B := B₀) U t₀ p.1 - permutedParameter (B := B₀) U t₀ p.2).re := by
    intro p hp
    change 0 ≤ (permutedParameter (B := B) (U * oldPre) t p.1 -
      permutedParameter (B := B) (U * oldPre) t p.2).re
    rw [hP]
    exact hFinalInv p hp
  have hCompInv : ∀ p ∈ permutationInversions B₀.length (H * R), 0 ≤ (t₀ p.1 - t₀ p.2).re := by
    rw [← hprod]
    exact inversion_real_nonneg_mul (B := B₀) U (τ * W) t₀ (fun p hp => (hEq p hp).ge) hFinalInv'
  have hHInv (p) (hp : p ∈ permutationInversions B.length H) :
      0 ≤ (permutedParameter (B := B) old t p.1 - permutedParameter (B := B) old t p.2).re :=
    segmentSuffixStep_inversion_nonneg (head := head) (chosen := chosen) ht hp
  have hNextInv (p) (hp : p ∈ permutationInversions B.length next) : 0 ≤ (t p.1 - t p.2).re := by
    rw [Complex.sub_re]
    exact sub_nonneg.mpr (ht ((mem_permutationInversions_iff _ _ _).mp hp).1.le)
  exact suffixRangeAt_of_finalComparison hC hH (B := B) (π := π) hπ (t := t)
    (old := old) (R := R) (next := next) (H := H) (U := U) (P := P) (τ := τ)
    h₁ hOldPre hHOld hP hHInv hNextInv hCompInv hEq hOld hprod hNextPre hlocal hcompare

/-- With the endpoint irreducibility condition, equal ranges propagate when
one entry of a segment is adjoined to the extracted suffix. -/
def DiscreteSeriesSuffixRangeStepFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (a : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (μ : Fin m → ℂ) (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m) (j : Fin (k i + 1)),
      let B := segmentShape n k
      let B' := permutedShape B u⁻¹
      let π' := permutedBlocks (B := B) u⁻¹ (segmentBlocks k π)
      let t := permutedParameter (B := B) u⁻¹ (segmentParameter k μ)
      let level := fun p => (t p).re
      Antitone level →
      let cut := fun d : ℕ => segmentSuffixCut level ((μ i).re + (k i : ℝ) / 2 - (d : ℝ) + 1)
      let len := fun d => (segmentSuffixEntries k u i d).card
      (∃ h : cut (j.val + 1) + len (j.val + 1) ≤ B'.length,
        DiscreteSeriesSuffixRangeAt S a (B := B') π' t (segmentSuffixStage k μ u i (j.val + 1))
          (reverseInterval (cut (j.val + 1)) (len (j.val + 1)) h)) →
      ∃ h : cut j.val + len j.val ≤ B'.length,
        DiscreteSeriesSuffixRangeAt S a (B := B') π' t (segmentSuffixStage k μ u i j.val)
          (reverseInterval (cut j.val) (len j.val) h)

set_option maxHeartbeats 6000000 in
private theorem suffixRangeStep (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hEndpoint : DiscreteSeriesSuffixEndpointRangeFor F S) : DiscreteSeriesSuffixRangeStepFor F S := by
  intro hI a m n k π hπ μ u i j B B' π' t level ht cut len hOld
  let head : Fin B'.length := segmentSuffixEntry k u i j
  let chosen : Finset (Fin B'.length) := segmentSuffixEntries k u i (j.val + 1)
  let c := segmentSuffixCut level (level head + 1)
  let d := segmentSuffixCut level (level head)
  have hRe : level head = (μ i).re + (k i : ℝ) / 2 - j.val := segmentSuffixEntry_re k μ u i j
  have hcut₀ : cut (j.val + 1) = d := by
    change segmentSuffixCut level ((μ i).re + (k i : ℝ) / 2 - ((j.val + 1 : ℕ) : ℝ) + 1) =
      segmentSuffixCut level (level head)
    rw [hRe, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hcut₁ : cut j.val = c := by
    change segmentSuffixCut level ((μ i).re + (k i : ℝ) / 2 - j.val + 1) =
      segmentSuffixCut level (level head + 1)
    rw [hRe]
  have hsmall : ∀ p ∈ chosen, level p < level head := segmentSuffixEntries_level_lt k μ u i j
  have hhead : head ∉ chosen := fun hp => (lt_irrefl _) (hsmall head hp)
  have hentries : segmentSuffixEntries k u i j.val = insert head chosen := segmentSuffixEntries_step k u i j
  have hlen₁ : len j.val = chosen.card + 1 := by
    change (segmentSuffixEntries k u i j.val).card = _
    rw [hentries, Finset.card_insert_of_notMem hhead]
  have hold : segmentSuffixStage k μ u i (j.val + 1) = segmentSuffixPosition d chosen := by
    change segmentSuffixPosition (cut (j.val + 1)) chosen = _
    rw [hcut₀]
  have hnext : segmentSuffixStage k μ u i j.val = segmentSuffixPosition c (insert head chosen) := by
    change segmentSuffixPosition (cut j.val) (segmentSuffixEntries k u i j.val) = _
    rw [hcut₁, hentries]
  rw [hcut₀, hold] at hOld
  rw [hcut₁, hlen₁, hnext]
  obtain ⟨h₀, hOld⟩ := hOld
  obtain ⟨h₁, hlocal, hcomp⟩ := hEndpoint hI a m n k π hπ μ u i j ht
  have hbound : c + (d - 1 - c) + (chosen.card + 1) ≤ B'.length := h₁
  have hπ' (p : Fin B'.length) : (π' p).IsIrreducibleAdmissible ∧
      ∃ x : ℝ, IsDiscreteSeriesBlock S (π' p) x := hπ ((segmentPosition k).symm (u p)).1
  refine ⟨by omega, ?_⟩
  exact suffixRangeAt_of_exchange hC hH (a := a) hπ' t head chosen ht hsmall h₀ h₁ hOld hlocal hcomp

/-- The suffix range induction step over ℝ and ℂ. -/
def DiscreteSeriesSuffixRangeStepStatement : Prop :=
  DiscreteSeriesSuffixRangeStepFor ℝ realParameterSystem ∧
    DiscreteSeriesSuffixRangeStepFor ℂ complexParameterSystem

theorem discreteSeriesSuffixRangeStep : DiscreteSeriesSuffixRangeStepStatement :=
  ⟨suffixRangeStep realDiscreteSeriesNormalizedCocycle realDiscreteInversionHolomorphy
      discreteSeriesSuffixEndpointRange.1,
    suffixRangeStep ComplexAdjacent.discreteSeriesNormalizedCocycle_complex discreteSeriesInversionHalfPlane.1
      discreteSeriesSuffixEndpointRange.2⟩

end Langlands.NormalizedIntertwining.Archimedean
