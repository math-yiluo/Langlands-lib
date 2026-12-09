import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointBandSegmentExchange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSingletonInducedRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointOrder

/-! # The endpoint criterion in a band exchange -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private intervalLengths intervalPosition_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalGrouping
open private intervalRefinementLabel_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalRefinement
open private singletonExchange_supported from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentSegmentExchange
open private exchangeAdjacentIntervals_inv intervalInverse_label from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentExchangeRegularity

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The sufficient irreducibility condition from failure of the endpoint inequalities
for linkage of a pair of twists of segment quotients. -/
def DiscreteSeriesEndpointPairIrreducibilityFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n k : Fin 2 → ℕ) (η : ∀ i, Block F (n i + 1))
    (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ),
    (∀ i, (η i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (η i) y) →
    (∀ i, IsSegmentQuotient (J i) (η i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    ¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2) →
    ∀ (N : ℕ) (hN : (∑ i, (k i + 1) * (n i + 1)) = N),
      let L : BlockShape N := ⟨2, fun i => (k i + 1) * (n i + 1),
        fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), hN⟩
      IsIrreducibleGKModule (inducedRep (B := L) J x) (inducedLie (B := L) J x)

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem value_eq_of_finFunction_heq {r r' : ℕ} (h : r = r')
    {s : Fin r → ℂ} {s' : Fin r' → ℂ} (hs : HEq s s')
    {j : Fin r} {j' : Fin r'} (hj : j.val = j'.val) : s j = s' j' := by
  subst r'
  rw [eq_of_heq hs, Fin.ext hj]

set_option maxHeartbeats 4500000 in
private theorem adjacentLocalRange_of_endpoints
    (hI : DiscreteSeriesEndpointPairIrreducibilityFor F S)
    (hR : DiscreteSeriesSingletonInducedRangeFor F S)
    (a : Fˣ) {N : ℕ} (B : BlockShape N) (π : Blocks F B) (t : Fin B.length → ℂ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (π i) y)
    (start extra : ℕ) (h : start + 1 + (extra + 1) ≤ B.length)
    (hslot : ∀ j : Fin B.length, start + 1 ≤ j.val → j.val < start + 1 + (extra + 1) →
      B.size j = B.size ⟨start + 1, by omega⟩ ∧ HEq (π j) (π ⟨start + 1, by omega⟩) ∧
      t j = t ⟨start + 1, by omega⟩ - ((j.val - (start + 1) : ℕ) : ℂ))
    (ht : (t ⟨start + 1, by omega⟩).re ≤ (t ⟨start, by omega⟩).re ∧
      (t ⟨start, by omega⟩).re < (t ⟨start + 1, by omega⟩).re + 1) :
    AdjacentSegmentLocalRangeAt S a π start (extra + 1) h t := by
  let g : start + ((extra + 1) + 1) ≤ B.length := by omega
  let C := intervalCoarseShape B g
  let R := intervalRefinement B g
  let i₀ : Fin C.length := ⟨start, by change start < B.length - (extra + 1); omega⟩
  let σ := exchangeAdjacentIntervals start 1 (extra + 1) h
  let σ' := intervalInnerPermutation B g σ (singletonExchange_supported (B := B) h) i₀
  let T := permutedShape (R i₀) σ'
  let v := intervalInnerParameter B g t 0 i₀
  let u := permutedParameter σ' v
  let k : Fin 2 → ℕ := intervalLengths 0 extra
  obtain ⟨n, η, J, x, hη, hJ, _, hx, hN, _, _, _, hlocal⟩ := hR a N B π t hπ start extra h hslot
  have hlen : T.length = extra + 2 := by
    change (if start = start then extra + 1 else 0) + 1 = extra + 2
    simp
  have hk₀ : k 0 = extra := rfl
  have hk₁ : k 1 = 0 := rfl
  have hsum : (∑ i, (k i + 1)) = T.length := by
    rw [Fin.sum_univ_two, hk₀, hk₁, hlen]
  let e (j : Fin T.length) := intervalRefinementLabel B g ⟨i₀, j⟩
  have he (j : Fin T.length) : (e j).val = start + j.val := by
    simp [e, intervalRefinementLabel_val, i₀]
  let j₀ : Fin T.length := ⟨0, by omega⟩
  let j₁ : Fin T.length := ⟨extra + 1, by omega⟩
  have hp (j : Fin T.length) : u j = t (σ⁻¹ (e j)) := by
    change t (e (σ'⁻¹ j)) - 0 = _
    rw [sub_zero]
    exact congrArg t (intervalInverse_label g σ (singletonExchange_supported (B := B) h) i₀ j)
  have hq₀ : σ⁻¹ (e j₀) = (⟨start + 1, by omega⟩ : Fin B.length) := by
    apply Fin.ext
    rw [exchangeAdjacentIntervals_inv, exchangeAdjacentIntervals_apply_val, he]
    simp only [j₀, add_zero]
    rw [ite_eq_left (by omega)]
  have hq₁ : σ⁻¹ (e j₁) = (⟨start, by omega⟩ : Fin B.length) := by
    apply Fin.ext
    rw [exchangeAdjacentIntervals_inv, exchangeAdjacentIntervals_apply_val, he]
    simp only [j₁]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  have ht₀ := congrArg Complex.re (value_eq_of_finFunction_heq hsum hx
    (j := segmentPosition k ⟨0, 0⟩) (j' := j₀) (by simp [k, j₀, intervalPosition_val]))
  have ht₁ := congrArg Complex.re (value_eq_of_finFunction_heq hsum hx
    (j := segmentPosition k ⟨1, 0⟩) (j' := j₁) (by simp [k, j₁, intervalPosition_val]; omega))
  change (segmentParameter k x (segmentPosition k ⟨0, 0⟩)).re = (u j₀).re at ht₀
  change (segmentParameter k x (segmentPosition k ⟨1, 0⟩)).re = (u j₁).re at ht₁
  rw [hp, hq₀] at ht₀
  rw [hp, hq₁] at ht₁
  rw [segmentParameter, Equiv.symm_apply_apply, Complex.add_re, Complex.ofReal_re] at ht₀ ht₁
  change (k 0 : ℝ) / 2 - ((0 : ℕ) : ℝ) + (x 0).re = _ at ht₀
  change (k 1 : ℝ) / 2 - ((0 : ℕ) : ℝ) + (x 1).re = _ at ht₁
  rw [Nat.cast_zero, sub_zero] at ht₀
  rw [hk₁, Nat.cast_zero, zero_div, sub_zero, zero_add] at ht₁
  apply hlocal
  refine hI n k η J x hη hJ ?_ (C.size i₀) hN
  rw [← ht₀, ← ht₁] at ht
  rintro (⟨_, hb⟩ | ⟨_, hb⟩)
  · rw [hk₁, Nat.cast_zero, zero_div, add_zero] at hb
    linarith [ht.1]
  · rw [hk₁, Nat.cast_zero, zero_div, add_zero] at hb
    linarith [ht.2]

/-- The endpoint irreducibility condition supplies the local comparison for every
crossing of a band whose real exponents lie in the unit interval above the segment top. -/
def DiscreteSeriesBandEndpointRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B) (t : Fin B.length → ℂ),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (π i) y) →
    ∀ (start left extra : ℕ) (h : start + left + (extra + 1) ≤ B.length),
    let b : Fin B.length := ⟨start + left, by omega⟩
    (∀ j : Fin B.length, start + left ≤ j.val → j.val < start + left + (extra + 1) →
      B.size j = B.size b ∧ HEq (π j) (π b) ∧ t j = t b - ((j.val - (start + left) : ℕ) : ℂ)) →
    (∀ j : Fin B.length, start ≤ j.val → j.val < start + left →
      (t b).re ≤ (t j).re ∧ (t j).re < (t b).re + 1) →
    BandSegmentLocalRangeAt S a π start left (extra + 1) h t

set_option maxHeartbeats 5000000 in
private theorem bandEndpointRange (hR : DiscreteSeriesSingletonInducedRangeFor F S) :
    DiscreteSeriesBandEndpointRangeFor F S := by
  intro hI a N B π t hπ start left extra h b hslot hband j hj tail
  let B' := permutedShape B tail
  let π' := permutedBlocks tail π
  let t' := permutedParameter (B := B) tail t
  have hloc : start + j + 1 + (extra + 1) ≤ B'.length := by
    change _ ≤ B.length
    omega
  let b' : Fin B'.length := ⟨start + j + 1, by omega⟩
  let j' : Fin B'.length := ⟨start + j, by omega⟩
  have hp (q : Fin B'.length) : (tail⁻¹ q).val =
      if start + j + 1 ≤ q.val ∧ q.val < start + j + 1 + (extra + 1) then
        q.val + (left - (j + 1))
      else if start + j + 1 + (extra + 1) ≤ q.val ∧ q.val < start + left + (extra + 1) then
        q.val - (extra + 1)
      else q.val := by
    change ((exchangeAdjacentIntervals _ _ _ _)⁻¹ q).val = _
    rw [exchangeAdjacentIntervals_inv, exchangeAdjacentIntervals_apply_val]
    split_ifs <;> omega
  have hb : tail⁻¹ b' = b := by
    apply Fin.ext
    have hpos : start + j + 1 ≤ b'.val ∧ b'.val < start + j + 1 + (extra + 1) := by
      change start + j + 1 ≤ start + j + 1 ∧ start + j + 1 < start + j + 1 + (extra + 1)
      omega
    rw [hp, ite_eq_left hpos]
    change start + j + 1 + (left - (j + 1)) = start + left
    omega
  apply adjacentLocalRange_of_endpoints hI hR a B' π' t' (fun q => hπ (tail⁻¹ q)) (start + j) extra hloc
  · intro q hq hq'
    have hpq := hp q
    rw [ite_eq_left ⟨hq, hq'⟩] at hpq
    obtain ⟨hs, he, ht⟩ := hslot (tail⁻¹ q) (by omega) (by omega)
    change B.size (tail⁻¹ q) = B.size (tail⁻¹ b') ∧ HEq (π (tail⁻¹ q)) (π (tail⁻¹ b')) ∧
      t (tail⁻¹ q) = t (tail⁻¹ b') - ((q.val - (start + j + 1) : ℕ) : ℂ)
    rw [hb]
    exact ⟨hs, he, by simpa only [show (tail⁻¹ q).val - (start + left) = q.val - (start + j + 1) by omega]
      using ht⟩
  · have hjfix : tail⁻¹ j' = j' := by
      apply Fin.ext
      rw [hp, ite_eq_right (by change ¬ (start + j + 1 ≤ start + j ∧ _); omega),
        ite_eq_right (by change ¬ (start + j + 1 + (extra + 1) ≤ start + j ∧ _); omega)]
    change (t (tail⁻¹ b')).re ≤ (t (tail⁻¹ j')).re ∧
      (t (tail⁻¹ j')).re < (t (tail⁻¹ b')).re + 1
    rw [hb, hjfix]
    exact hband j' (by change start ≤ start + j; omega) (by change start + j < start + left; omega)

/-- The conditional band-local range criterion over ℝ and ℂ. -/
def DiscreteSeriesBandEndpointRangeStatement : Prop :=
  DiscreteSeriesBandEndpointRangeFor ℝ realParameterSystem ∧
    DiscreteSeriesBandEndpointRangeFor ℂ complexParameterSystem

theorem discreteSeriesBandEndpointRange : DiscreteSeriesBandEndpointRangeStatement :=
  ⟨bandEndpointRange discreteSeriesSingletonInducedRange.1,
    bandEndpointRange discreteSeriesSingletonInducedRange.2⟩

end Langlands.NormalizedIntertwining.Archimedean
