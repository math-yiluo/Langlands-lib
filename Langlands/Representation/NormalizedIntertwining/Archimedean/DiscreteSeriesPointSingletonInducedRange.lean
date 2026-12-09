import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentExchangeRegularity
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalImage

/-! # The induced range in a singleton exchange -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor
open private intervalLengths from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalGrouping
open private intervalRefinementLabel_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalRefinement
open private reverseInterval_supported singletonExchange_supported intervalInnerPermutation_product from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentSegmentExchange
open private intervalInverse_label from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentExchangeRegularity

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In the active block of a singleton exchange, the comparison reversal range
is the induction of the segment quotient and the singleton quotient. -/
def DiscreteSeriesSingletonInducedRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B) (t : Fin B.length → ℂ),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (start extra : ℕ) (h : start + 1 + (extra + 1) ≤ B.length),
    let b : Fin B.length := ⟨start + 1, by omega⟩
    (∀ j : Fin B.length, start + 1 ≤ j.val → j.val < start + 1 + (extra + 1) →
      B.size j = B.size b ∧ HEq (π j) (π b) ∧ t j = t b - ((j.val - (start + 1) : ℕ) : ℂ)) →
    let g : start + ((extra + 1) + 1) ≤ B.length := by omega
    let C := intervalCoarseShape B g
    let R := intervalRefinement B g
    let i₀ : Fin C.length := ⟨start, by change start < B.length - (extra + 1); omega⟩
    let ρ := reverseInterval (start + 1) (extra + 1) h
    let σ := exchangeAdjacentIntervals start 1 (extra + 1) h
    let W := reverseInterval start (extra + 1) (by omega : start + (extra + 1) ≤ B.length)
    let ρ' := intervalInnerPermutation B g ρ (reverseInterval_supported h (by omega) (by omega)) i₀
    let σ' := intervalInnerPermutation B g σ (singletonExchange_supported (B := B) h) i₀
    let W' := intervalInnerPermutation B g W
      (reverseInterval_supported (by omega : start + (extra + 1) ≤ B.length) le_rfl (by omega)) i₀
    let δ := intervalInnerBlocks B g π i₀
    let v := intervalInnerParameter B g t 0 i₀
    let T := permutedShape (R i₀) σ'
    let ε := permutedBlocks σ' δ
    let u := permutedParameter σ' v
    let k : Fin 2 → ℕ := intervalLengths 0 extra
    ∃ (n : Fin 2 → ℕ) (η : ∀ i, Block F (n i + 1))
      (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ),
      (∀ i, (η i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (η i) y) ∧
      (∀ i, IsSegmentQuotient (J i) (η i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) ∧
      HEq (segmentBlocks k η) ε ∧ HEq (segmentParameter k x) u ∧
      ∃ (hN : (∑ i, (k i + 1) * (n i + 1)) = C.size i₀),
        let L : BlockShape (C.size i₀) := ⟨2, fun i => (k i + 1) * (n i + 1),
          fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), hN⟩
        ∃ (H : InducedMap (B := L) J x (permutedBlocks (σ' * ρ') δ) (permutedParameter (σ' * ρ') v)),
          Function.Injective H.val ∧
          (∀ Q, IsNormalizedValue S a (B := T) W' ε u Q → inducedFunctionRange H = inducedFunctionRange Q) ∧
          (IsIrreducibleGKModule (inducedRep (B := L) J x) (inducedLie (B := L) J x) →
            AdjacentSegmentLocalRangeAt S a π start (extra + 1) h t)

set_option maxHeartbeats 8000000 in
private theorem singletonInducedRange {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hI : DiscreteSeriesIntervalImageFor F S) :
    DiscreteSeriesSingletonInducedRangeFor F S := by
  intro a N B π t hπ start extra h b hslot g C R i₀ ρ σ W ρ' σ' W' δ v T ε u k
  have hlen : T.length = extra + 2 := by
    change (if start = start then extra + 1 else 0) + 1 = extra + 2
    simp
  have hfront : 0 + (extra + 1) ≤ T.length := by omega
  let e (j : Fin T.length) := intervalRefinementLabel B g ⟨i₀, j⟩
  have he (j : Fin T.length) : (e j).val = start + j.val := by
    simp [e, intervalRefinementLabel_val, i₀]
  have hW : W' = reverseInterval 0 (extra + 1) hfront := by
    ext j
    have hlabel := congrArg Fin.val (intervalInnerPermutation_label B g W
      (reverseInterval_supported (by omega : start + (extra + 1) ≤ B.length) le_rfl (by omega)) i₀ j)
    change (e (W' j)).val = (W (e j)).val at hlabel
    rw [he, reverseInterval_apply_val, he] at hlabel
    rw [reverseInterval_apply_val]
    split_ifs at hlabel ⊢ <;> omega
  let p (j : Fin T.length) := σ⁻¹ (e j)
  have hp (j : Fin T.length) (hj : j.val < extra + 1) : (p j).val = start + 1 + j.val := by
    change (exchangeAdjacentIntervals start (extra + 1) 1 (by omega : start + (extra + 1) + 1 ≤ B.length)
      (e j)).val = _
    rw [exchangeAdjacentIntervals_apply_val, he, ite_eq_left (by omega)]
    omega
  have hpLabel (j : Fin T.length) : e (σ'⁻¹ j) = p j :=
    intervalInverse_label g σ (singletonExchange_supported (B := B) h) i₀ j
  let first : Fin T.length := ⟨0, by omega⟩
  have hfirst : p first = b := by
    apply Fin.ext
    rw [hp first (by change 0 < extra + 1; omega)]
    exact Nat.add_zero _
  have hsize (j : Fin T.length) : T.size j = B.size (p j) := by
    change B.size (e (σ'⁻¹ j)) = _
    rw [hpLabel]
  have hblock (j : Fin T.length) : HEq (ε j) (π (p j)) := by
    change HEq (π (e (σ'⁻¹ j))) _
    exact congr_arg_heq π (hpLabel j)
  have hparam (j : Fin T.length) : u j = t (p j) := by
    change t (e (σ'⁻¹ j)) - 0 = _
    rw [hpLabel, sub_zero]
  have hε (j : Fin T.length) : (ε j).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (ε j) y :=
    hπ (e (σ'⁻¹ j))
  have hsegment (j : Fin T.length) (_ : 0 ≤ j.val) (hj : j.val < 0 + (extra + 1)) :
      T.size j = T.size first ∧ HEq (ε j) (ε first) ∧
        u j = u first - ((j.val - 0 : ℕ) : ℂ) := by
    have hpj := hp j (by omega)
    obtain ⟨hs, hb, ht⟩ := hslot (p j) (by omega) (by omega)
    refine ⟨?_, (hblock j).trans (hb.trans ((hfirst ▸ hblock first).symm)), ?_⟩
    · rw [hsize, hsize, hfirst]
      exact hs
    · rw [hparam, hparam, hfirst]
      simpa [hpj] using ht
  have hProd : W' * σ' = σ' * ρ' := by
    have hsupport (j : Fin B.length) (hj : ¬ (start ≤ j.val ∧ j.val < start + ((extra + 1) + 1))) :
        (σ * ρ) j = j := by
      change σ (ρ j) = j
      rw [reverseInterval_supported (B := B) h (by omega) (by omega) j hj,
        singletonExchange_supported h j hj]
    exact (intervalInnerPermutation_product g W σ (σ * ρ)
      (exchangeAdjacentIntervals_reversal start 1 (extra + 1) h) _ _ hsupport i₀).trans
      (intervalInnerPermutation_product g σ ρ (σ * ρ) rfl _ _ hsupport i₀).symm
  let realizedAt (w : Equiv.Perm (Fin T.length)) :=
    ∃ (n : Fin 2 → ℕ) (η : ∀ i, Block F (n i + 1))
      (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ),
      (∀ i, (η i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (η i) y) ∧
      (∀ i, IsSegmentQuotient (J i) (η i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) ∧
      HEq (segmentBlocks k η) ε ∧ HEq (segmentParameter k x) u ∧
      ∃ (hN : (∑ i, (k i + 1) * (n i + 1)) = C.size i₀),
        let L : BlockShape (C.size i₀) := ⟨2, fun i => (k i + 1) * (n i + 1),
          fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), hN⟩
        ∃ G : InducedMap (B := L) J x (permutedBlocks w ε) (permutedParameter w u),
          Function.Injective G.val ∧
          ∀ Q, IsNormalizedValue S a (B := T) w ε u Q → inducedFunctionRange G = inducedFunctionRange Q
  have hpair : realizedAt W' := by
    rw [hW]
    obtain ⟨m, n, k', η, J, x, hη, hJ, hm, hk, hN, _, hblocks, hparams, _, G, hG, hrange⟩ :=
      hI a (C.size i₀) T ε u hε 0 extra hfront hsegment
    have hm' : m = 2 := by omega
    subst hm'
    subst k'
    refine ⟨n, η, J, x, hη, hJ, hblocks, hparams, hN, G, hG, fun Q hQ => ?_⟩
    have hr := hrange Q hQ
    rw [inducedFunctionRange, inducedFunctionRange,
      Set.range_comp' Subtype.val G.val, Set.range_comp' Subtype.val Q.val,
      ← LinearMap.coe_range, ← LinearMap.coe_range, hr]
  obtain ⟨n, η, J, x, hη, hJ, hblocks, hparams, hN, G, hG, hGr⟩ := hpair
  refine ⟨n, η, J, x, hη, hJ, hblocks, hparams, hN, ?_⟩
  let L : BlockShape (C.size i₀) := ⟨2, fun i => (k i + 1) * (n i + 1),
    fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), hN⟩
  have htransport (ξ : Equiv.Perm (Fin (R i₀).length)) (hξ : ξ = W' * σ') :
      ∃ H : InducedMap (B := L) J x (permutedBlocks (B := R i₀) ξ δ)
          (permutedParameter (B := R i₀) ξ v),
        Function.Injective H.val ∧ inducedFunctionRange H = inducedFunctionRange G := by
    subst ξ
    exact ⟨G, hG, rfl⟩
  obtain ⟨H, hH, hHr⟩ := htransport (σ' * ρ') hProd.symm
  refine ⟨H, hH, fun Q hQ => hHr.trans (hGr Q hQ), ?_⟩
  intro hIrred E Q _ hQ
  exact Or.inr ⟨L, J, x, H, hH, hHr.trans (hGr Q hQ), hIrred⟩

/-- The two-factor realization of the active reversal range over ℝ and ℂ. -/
def DiscreteSeriesSingletonInducedRangeStatement : Prop :=
  DiscreteSeriesSingletonInducedRangeFor ℝ realParameterSystem ∧
    DiscreteSeriesSingletonInducedRangeFor ℂ complexParameterSystem

theorem discreteSeriesSingletonInducedRange : DiscreteSeriesSingletonInducedRangeStatement :=
  ⟨singletonInducedRange discreteSeriesIntervalImage.1, singletonInducedRange discreteSeriesIntervalImage.2⟩

end Langlands.NormalizedIntertwining.Archimedean
