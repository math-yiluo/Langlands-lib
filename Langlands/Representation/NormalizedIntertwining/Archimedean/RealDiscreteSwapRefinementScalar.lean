import Langlands.LocalFactor.Archimedean.RealSwapGamma
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteBlockQuotient
import Langlands.Representation.Archimedean.RealTiedDiscreteScalarCommutantCases
import Langlands.Global.RankinSelberg.RealParameterDeterminant

/-! # Opposite real normalizing scalars under character refinement -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.RealSwapRefinement

open Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.LocalFactor.Archimedean.RealSwapGamma
open Langlands.Global.RankinSelbergGlobal
open Complex

local notation "dual" => RealLocalJacquet.dualBlock
local notation "expOf" => realBlockComplexExponent

/-- The effective exponent difference, including the block exponents. -/
def difference (d e : RealBlock) (z : ℂ) : ℂ := z + expOf d - expOf e

private theorem difference_swap (d e : RealBlock) (z : ℂ) :
    difference e d (-z) = -difference d e z := by unfold difference; ring

/-- The scalar by which normalization multiplies the unnormalized swap. -/
def swapScalar (a : ℝˣ) (d e : RealBlock) (z : ℂ) : ℂ :=
  (realParameterSystem.pairEpsilon [d] [dual e] a z : ℂ) *
    (realPairLFactor [d] [dual e]).denominator z /
      (realPairLFactor [d] [dual e]).denominator (1 + z)

private def gammaStep (d e : RealBlock) (z : ℂ) : ℂ :=
  (realPairLFactor [d] [dual e]).denominator z /
    (realPairLFactor [d] [dual e]).denominator (1 + z)

private def complexStep (k : ℕ) (u : ℂ) : ℂ :=
  (u + (k : ℂ) / 2) / (2 * (Real.pi : ℂ))

private theorem gammaComplexStep (u : ℂ) (hu : u.im ≠ 0) :
    gammaComplex.denominator u / gammaComplex.denominator (1 + u) =
      u / (2 * (Real.pi : ℂ)) := by
  have hΓ : gammaComplex.denominator (1 + u) ≠ 0 := by
    intro h
    obtain ⟨l, hl⟩ := (gammaComplex_isPole (1 + u)).mp h
    have him := congrArg Complex.im hl
    exact hu (by simpa using him)
  have h := gammaComplex_denominator_recurrence u
  rw [add_comm u 1] at h
  rw [h]
  field_simp [hΓ]

private theorem gammaStep_character (c d : RealCharacterData) (z : ℂ) :
    gammaStep (.character c) (.character d) z =
      realStep (difference (.character c) (.character d) z + (((c.parity + d.parity).val : ℕ) : ℂ)) := by
  unfold gammaStep
  change (realPairLFactor [.character c] [.character d.inverse]).denominator z /
    (realPairLFactor [.character c] [.character d.inverse]).denominator (1 + z) = _
  simp only [realPairLFactor, realPairBlocks, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, RealBlock.tensor, realLFactor_singleton, RealBlock.lFactor_character,
    ReciprocalEntire.shift, RealCharacterData.mul, RealCharacterData.inverse, realStep,
    difference, realBlockComplexExponent]
  rw [show 1 + z + (c.exponent + -d.exponent + (((c.parity + d.parity).val : ℕ) : ℂ)) =
    z + c.exponent - d.exponent + (((c.parity + d.parity).val : ℕ) : ℂ) + 1 by ring,
    show z + (c.exponent + -d.exponent + (((c.parity + d.parity).val : ℕ) : ℂ)) =
      z + c.exponent - d.exponent + (((c.parity + d.parity).val : ℕ) : ℂ) by ring]
  change (Gammaℝ _)⁻¹ / (Gammaℝ _)⁻¹ = _
  rw [inv_div_inv]

private theorem gammaStep_character_induced (c : RealCharacterData) (d : ComplexCharacterData)
    (z : ℂ) (hz : (difference (.character c) (.induced d) z).im ≠ 0) :
    gammaStep (.character c) (.induced d) z =
      complexStep d.weight.natAbs (difference (.character c) (.induced d) z) := by
  let u := difference (.character c) (.induced d) z + (d.weight.natAbs : ℂ) / 2
  have hu : u.im ≠ 0 := by simpa [u, add_im] using hz
  have h (t : ℂ) : (realPairLFactor [.character c] [dual (.induced d)]).denominator t =
      gammaComplex.denominator (t + (c.exponent - d.exponent) + (d.weight.natAbs : ℂ) / 2) := by
    simp only [RealLocalJacquet.dualBlock, realPairLFactor, realPairBlocks, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, RealBlock.tensor, realLFactor_singleton,
      RealBlock.lFactor_induced, ReciprocalEntire.shift, ComplexCharacterData.twistReal,
      ComplexCharacterData.inverse, Int.natAbs_neg]
    congr 1
    ring
  rw [gammaStep, h, h]
  have h₀ : z + (c.exponent - d.exponent) + (d.weight.natAbs : ℂ) / 2 = u := by
    simp only [u, difference, realBlockComplexExponent]
    ring
  rw [h₀, show 1 + z + (c.exponent - d.exponent) + (d.weight.natAbs : ℂ) / 2 =
    1 + u by linear_combination h₀, gammaComplexStep u hu]
  rfl

private theorem gammaStep_induced_character (d : ComplexCharacterData) (c : RealCharacterData)
    (z : ℂ) (hz : (difference (.induced d) (.character c) z).im ≠ 0) :
    gammaStep (.induced d) (.character c) z =
      complexStep d.weight.natAbs (difference (.induced d) (.character c) z) := by
  let u := difference (.induced d) (.character c) z + (d.weight.natAbs : ℂ) / 2
  have hu : u.im ≠ 0 := by simpa [u, add_im] using hz
  have h (t : ℂ) : (realPairLFactor [.induced d] [dual (.character c)]).denominator t =
      gammaComplex.denominator (t + (d.exponent - c.exponent) + (d.weight.natAbs : ℂ) / 2) := by
    simp only [RealLocalJacquet.dualBlock, realPairLFactor, realPairBlocks, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, RealBlock.tensor, realLFactor_singleton,
      RealBlock.lFactor_induced, ReciprocalEntire.shift, ComplexCharacterData.twistReal,
      RealCharacterData.inverse]
    congr 1
    ring
  rw [gammaStep, h, h]
  have h₀ : z + (d.exponent - c.exponent) + (d.weight.natAbs : ℂ) / 2 = u := by
    simp only [u, difference, realBlockComplexExponent]
    ring
  rw [h₀, show 1 + z + (d.exponent - c.exponent) + (d.weight.natAbs : ℂ) / 2 =
    1 + u by linear_combination h₀, gammaComplexStep u hu]
  rfl

private theorem gammaStep_induced_induced (d e : ComplexCharacterData)
    (z : ℂ) (hz : (difference (.induced d) (.induced e) z).im ≠ 0) :
    gammaStep (.induced d) (.induced e) z =
      complexStep (d.weight - e.weight).natAbs (difference (.induced d) (.induced e) z) *
        complexStep (d.weight + e.weight).natAbs (difference (.induced d) (.induced e) z) := by
  let k₁ := (d.weight - e.weight).natAbs
  let k₂ := (d.weight + e.weight).natAbs
  let u := difference (.induced d) (.induced e) z
  have h₁ : (u + (k₁ : ℂ) / 2).im ≠ 0 := by simpa [add_im] using hz
  have h₂ : (u + (k₂ : ℂ) / 2).im ≠ 0 := by simpa [add_im] using hz
  have h (t : ℂ) : (realPairLFactor [.induced d] [dual (.induced e)]).denominator t =
      gammaComplex.denominator (t + d.exponent - e.exponent + (k₁ : ℂ) / 2) *
        gammaComplex.denominator (t + d.exponent - e.exponent + (k₂ : ℂ) / 2) := by
    change (realLFactor ([.induced (d.mul e.inverse)] ++ [.induced (d.mul e.inverse.conj)])).denominator t =
      _
    rw [realLFactor_append, ReciprocalEntire.denominator_mul, realLFactor_singleton, realLFactor_singleton]
    simp only [RealBlock.lFactor_induced, ReciprocalEntire.shift, ComplexCharacterData.mul,
      ComplexCharacterData.inverse, ComplexCharacterData.conj, k₁, k₂, neg_neg, sub_eq_add_neg]
    congr 2 <;> ring
  have ht (k : ℕ) : 1 + z + d.exponent - e.exponent + (k : ℂ) / 2 = 1 + (u + (k : ℂ) / 2) := by
    change _ = 1 + (z + d.exponent - e.exponent + (k : ℂ) / 2)
    ring
  rw [gammaStep, h, h, ht, ht, mul_div_mul_comm]
  change (gammaComplex.denominator (u + (k₁ : ℂ) / 2) /
      gammaComplex.denominator (1 + (u + (k₁ : ℂ) / 2))) *
    (gammaComplex.denominator (u + (k₂ : ℂ) / 2) /
      gammaComplex.denominator (1 + (u + (k₂ : ℂ) / 2))) = _
  rw [gammaComplexStep _ h₁, gammaComplexStep _ h₂]
  rfl

private def gammaOpposite (d e : RealBlock) (z : ℂ) : ℂ :=
  gammaStep d e z * gammaStep e d (-z)

private theorem gammaOpposite_character (c d : RealCharacterData) (z : ℂ) :
    gammaOpposite (.character c) (.character d) z =
      realPair (c.parity + d.parity) (difference (.character c) (.character d) z) := by
  rw [gammaOpposite, gammaStep_character, gammaStep_character, difference_swap,
    add_comm d.parity c.parity]
  rfl

private theorem gammaOpposite_mixed (c : RealCharacterData) (d : ComplexCharacterData)
    (z : ℂ) (hz : (difference (.character c) (.induced d) z).im ≠ 0) :
    gammaOpposite (.character c) (.induced d) z =
      inducedPair d.weight.natAbs (difference (.character c) (.induced d) z) := by
  have hz' : (difference (.induced d) (.character c) (-z)).im ≠ 0 := by
    rw [difference_swap, neg_im]
    exact neg_ne_zero.mpr hz
  rw [gammaOpposite, gammaStep_character_induced c d z hz, gammaStep_induced_character d c (-z) hz',
    difference_swap]
  rfl

private theorem gammaOpposite_swap (d e : RealBlock) (z : ℂ) :
    gammaOpposite e d (-z) = gammaOpposite d e z := by
  rw [gammaOpposite, gammaOpposite, neg_neg, mul_comm]

private theorem gammaOpposite_induced (d e : ComplexCharacterData)
    (hd : 0 ≤ d.weight) (he : 0 ≤ e.weight)
    (z : ℂ) (hz : (difference (.induced d) (.induced e) z).im ≠ 0) :
    gammaOpposite (.induced d) (.induced e) z =
      inducedPair (d.weight.natAbs + e.weight.natAbs) (difference (.induced d) (.induced e) z) *
      inducedPair (((d.weight.natAbs : ℕ) : ℤ) - e.weight.natAbs).natAbs
        (difference (.induced d) (.induced e) z) := by
  have hz' : (difference (.induced e) (.induced d) (-z)).im ≠ 0 := by
    rw [difference_swap, neg_im]
    exact neg_ne_zero.mpr hz
  have h₁ : (e.weight - d.weight).natAbs = (d.weight - e.weight).natAbs := by
    rw [← neg_sub, Int.natAbs_neg]
  have h₂ : (d.weight + e.weight).natAbs = d.weight.natAbs + e.weight.natAbs := by omega
  have h₃ : (((d.weight.natAbs : ℕ) : ℤ) - e.weight.natAbs).natAbs = (d.weight - e.weight).natAbs := by
    rw [Int.natAbs_of_nonneg hd, Int.natAbs_of_nonneg he]
  rw [gammaOpposite, gammaStep_induced_induced d e z hz, gammaStep_induced_induced e d (-z) hz',
    difference_swap, h₁, add_comm e.weight d.weight, h₂, h₃]
  unfold inducedPair complexStep
  ac_rfl

open RealTemperedForm (cHigh cLow)

/-- Multiply a scalar over every pair of two lists of refining characters. -/
def crossingProduct (F : RealCharacterData → RealCharacterData → ℂ)
    (xs ys : List RealCharacterData) : ℂ :=
  (xs.map fun c => (ys.map fun d => F c d).prod).prod

private theorem crossingProduct_swap (F : RealCharacterData → RealCharacterData → ℂ)
    (xs ys : List RealCharacterData) :
    crossingProduct (fun d c => F c d) ys xs = crossingProduct F xs ys := by
  induction xs with
  | nil => simp [crossingProduct]
  | cons c xs ih =>
    simp only [crossingProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [List.prod_map_mul, ih]

private theorem crossingProduct_mul (F G : RealCharacterData → RealCharacterData → ℂ)
    (xs ys : List RealCharacterData) :
    crossingProduct (fun c d => F c d * G c d) xs ys =
    crossingProduct F xs ys * crossingProduct G xs ys := by
  simp only [crossingProduct, List.prod_map_mul]

private theorem high_low_parity (d : ComplexCharacterData) :
    (d.weight.natAbs + (cHigh d).parity.val + (cLow d).parity.val) % 2 = 1 := by
  change (d.weight.natAbs + 0 + (d.weight.natAbs + 1) % 2) % 2 = 1
  omega

private theorem high_low_parity_add (d : ComplexCharacterData) (p : Fin 2) :
    (d.weight.natAbs + ((cHigh d).parity + p).val + ((cLow d).parity + p).val) % 2 = 1 := by
  have h := high_low_parity d
  simp only [Fin.val_add]
  omega

private theorem difference_high (d : ComplexCharacterData) (e : RealBlock) (z : ℂ) :
    difference (.character (cHigh d)) e z =
      difference (.induced d) e z + (d.weight.natAbs : ℂ) / 2 := by
  change z + (d.exponent + (d.weight.natAbs : ℂ) / 2) - expOf e = _
  unfold difference realBlockComplexExponent
  ring

private theorem difference_low (d : ComplexCharacterData) (e : RealBlock) (z : ℂ) :
    difference (.character (cLow d)) e z =
      difference (.induced d) e z - (d.weight.natAbs : ℂ) / 2 := by
  change z + (d.exponent - (d.weight.natAbs : ℂ) / 2) - expOf e = _
  unfold difference realBlockComplexExponent
  ring

private theorem difference_high_right (d : RealBlock) (e : ComplexCharacterData) (z : ℂ) :
    difference d (.character (cHigh e)) z =
      difference d (.induced e) z - (e.weight.natAbs : ℂ) / 2 := by
  change z + expOf d - (e.exponent + (e.weight.natAbs : ℂ) / 2) = _
  unfold difference realBlockComplexExponent
  ring

private theorem difference_low_right (d : RealBlock) (e : ComplexCharacterData) (z : ℂ) :
    difference d (.character (cLow e)) z =
      difference d (.induced e) z + (e.weight.natAbs : ℂ) / 2 := by
  change z + expOf d - (e.exponent - (e.weight.natAbs : ℂ) / 2) = _
  unfold difference realBlockComplexExponent
  ring

private theorem gammaOpposite_refine_mixed (d : ComplexCharacterData) (hd : 0 < d.weight)
    (c : RealCharacterData) (z : ℂ) (hz : (difference (.induced d) (.character c) z).im ≠ 0) :
    crossingProduct (fun f g => gammaOpposite (.character f) (.character g) z)
        (realBlockCharacters (.induced d)) (realBlockCharacters (.character c)) =
      gammaOpposite (.induced d) (.character c) z := by
  have hz' : (difference (.character c) (.induced d) (-z)).im ≠ 0 := by
    rw [difference_swap, neg_im]
    exact neg_ne_zero.mpr hz
  simp only [crossingProduct, realBlockCharacters, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, gammaOpposite_character, difference_high, difference_low]
  rw [mul_comm, realPair_mul_of_induced _ (Int.natAbs_pos.mpr hd.ne') _ _
    (high_low_parity_add d c.parity) _ hz]
  rw [← gammaOpposite_swap (.induced d) (.character c) z, gammaOpposite_mixed c d (-z) hz', difference_swap]
  unfold inducedPair
  rw [neg_neg, mul_comm]

private theorem gammaOpposite_refine (d e : RealBlock)
    (hd : ∀ x, d = .induced x → 0 < x.weight) (he : ∀ x, e = .induced x → 0 < x.weight)
    (z : ℂ) (hz : (difference d e z).im ≠ 0) :
    crossingProduct (fun c f => gammaOpposite (.character c) (.character f) z)
        (realBlockCharacters d) (realBlockCharacters e) =
      gammaOpposite d e z := by
  cases d with
  | character c =>
    cases e with
    | character f => simp [crossingProduct, realBlockCharacters]
    | induced f =>
      have h := gammaOpposite_refine_mixed f (he f rfl) c (-z)
        (by simpa only [difference_swap, neg_im, neg_ne_zero] using hz)
      simp_rw [gammaOpposite_swap] at h
      rw [crossingProduct_swap] at h
      exact h
  | induced d =>
    cases e with
    | character c => exact gammaOpposite_refine_mixed d (hd d rfl) c z hz
    | induced e =>
      rw [gammaOpposite_induced d e (hd d rfl).le (he e rfl).le z hz]
      simp only [crossingProduct, realBlockCharacters, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, gammaOpposite_character, difference_high, difference_low,
        difference_high_right, difference_low_right]
      rw [← realPair_tensor_of_induced d.weight.natAbs e.weight.natAbs
        (Int.natAbs_pos.mpr (hd d rfl).ne') (cHigh d).parity (cLow d).parity
        (cLow e).parity (cHigh e).parity (high_low_parity d) _ hz]
      ring_nf

private def phasePower : RealBlock → ℕ
  | .character d => d.parity.val
  | .induced d => d.weight.natAbs + 1

private def pairPhasePower (d e : RealBlock) : ℕ :=
  ((realPairBlocks [d] [dual e]).map phasePower).sum

private theorem pairPhasePower_swap (d e : RealBlock) : pairPhasePower e d = pairPhasePower d e := by
  cases d <;> cases e <;>
    simp only [pairPhasePower, realPairBlocks, RealLocalJacquet.dualBlock, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, RealBlock.tensor, phasePower, RealCharacterData.inverse, RealCharacterData.mul,
      ComplexCharacterData.inverse, ComplexCharacterData.mul, ComplexCharacterData.conj,
      ComplexCharacterData.twistReal, Int.natAbs_neg, neg_neg]
  · rw [add_comm]
  · rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← neg_sub, Int.natAbs_neg, add_comm _ (_ : ℤ)]

private theorem pairPhasePower_mod (d e : RealBlock) :
    pairPhasePower d e % 2 = (d.rank * phasePower e + e.rank * phasePower d) % 2 := by
  cases d <;> cases e <;>
    simp only [pairPhasePower, realPairBlocks, RealLocalJacquet.dualBlock, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, RealBlock.tensor, phasePower, RealBlock.rank, RealCharacterData.inverse,
      RealCharacterData.mul, Fin.val_add, ComplexCharacterData.inverse, ComplexCharacterData.mul,
      ComplexCharacterData.conj, ComplexCharacterData.twistReal, Int.natAbs_neg, neg_neg] <;> omega

private theorem product_standardEpsilon (ds : List RealBlock) :
    (ds.map fun x => (x.standardEpsilon : ℂ)).prod = Complex.I ^ (ds.map phasePower).sum := by
  induction ds with
  | nil => simp
  | cons x ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
    congr 1
    cases x <;> rfl

private theorem determinant_dual (d : RealBlock) (a : ℝˣ) :
    (dual d).determinant a = (d.determinant a)⁻¹ := by
  cases d with
  | character c => rfl
  | induced d =>
    have hs : (realSign a)⁻¹ = realSign a :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_two, RealJacquet.realSign_sq])
    change realSign a * (d.character (realToComplex a))⁻¹ =
      (realSign a * d.character (realToComplex a))⁻¹
    rw [mul_inv, hs]

private theorem coe_determinant (ds : List RealBlock) (a : ℝˣ) :
    (RealJacquet.determinant ds a : ℂ) = (ds.map fun x => (x.determinant a : ℂ)).prod := by
  induction ds with
  | nil => rfl
  | cons x ds ih =>
    change (x.determinant a : ℂ) * (RealJacquet.determinant ds a : ℂ) =
      (x.determinant a : ℂ) * (ds.map fun x => (x.determinant a : ℂ)).prod
    rw [ih]

private theorem determinant_pair_cancel (d e : RealBlock) (a : ℝˣ) :
    RealJacquet.determinant (realPairBlocks [d] [dual e]) a *
      RealJacquet.determinant (realPairBlocks [e] [dual d]) a = 1 := by
  rw [RealJacquet.determinant_realPairBlocks, RealJacquet.determinant_realPairBlocks]
  simp only [realRank_cons, realRank_nil, add_zero, RealLocalJacquet.rank_dualBlock, RealJacquet.determinant,
    List.map_cons, List.map_nil, List.prod_nil, List.prod_cons, mul_one, determinant_dual]
  group

private def signPhase (d : RealBlock) : ℂ := (-1 : ℂ) ^ phasePower d

private theorem signPow_mod (l : ℕ) : (-1 : ℂ) ^ l = (-1 : ℂ) ^ (l % 2) := by
  conv_lhs => rw [← Nat.mod_add_div l 2]
  rw [pow_add, pow_mul]
  norm_num

private def epsilonOpposite (a : ℝˣ) (d e : RealBlock) (z : ℂ) : ℂ :=
  (realParameterSystem.pairEpsilon [d] [dual e] a z : ℂ) *
    (realParameterSystem.pairEpsilon [e] [dual d] a (-z) : ℂ)

private def haarFactor (a : ℝˣ) : ℂ :=
  (NNReal.sqrt ‖(a : ℝ)‖₊ : ℂ) ^ 2 * ((|(a : ℝ)| : ℝ) : ℂ) ^ (-2 : ℂ)

private theorem epsilonOpposite_eq (a : ℝˣ) (d e : RealBlock) (z : ℂ) :
    epsilonOpposite a d e z =
      haarFactor a ^ (d.rank * e.rank) * signPhase d ^ e.rank * signPhase e ^ d.rank := by
  let P := realPairBlocks [d] [dual e]
  let Q := realPairBlocks [e] [dual d]
  let c := NNReal.sqrt ‖(a : ℝ)‖₊
  let b : ℂ := ((|(a : ℝ)| : ℝ) : ℂ)
  let r := d.rank * e.rank
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero)
  have hP : realRank P = r := by
    simp only [P, r, realRank_realPairBlocks, realRank_cons, realRank_nil, add_zero, RealLocalJacquet.rank_dualBlock]
  have hQ : realRank Q = r := by
    simp only [Q, r, realRank_realPairBlocks, realRank_cons, realRank_nil, add_zero, RealLocalJacquet.rank_dualBlock, mul_comm]
  have hD : (RealJacquet.determinant P a : ℂ) * (RealJacquet.determinant Q a : ℂ) = 1 :=
    congrArg (fun w : ℂˣ => (w : ℂ)) (determinant_pair_cancel d e a)
  have hc : 0 < c := NNReal.sqrt_pos.mpr (nnnorm_pos.mpr a.ne_zero)
  change (realEpsilon P a c hc z : ℂ) * (realEpsilon Q a c hc (-z) : ℂ) = _
  rw [coe_realEpsilon, coe_realEpsilon, hP, hQ, ← coe_determinant, ← coe_determinant,
    product_standardEpsilon, product_standardEpsilon]
  change ((c : ℂ) ^ r * (RealJacquet.determinant P a : ℂ) * b ^ ((r : ℂ) * (z - 1)) *
    Complex.I ^ pairPhasePower d e) *
    ((c : ℂ) ^ r * (RealJacquet.determinant Q a : ℂ) * b ^ ((r : ℂ) * (-z - 1)) *
    Complex.I ^ pairPhasePower e d) = _
  rw [pairPhasePower_swap d e]
  calc
    _ = ((c : ℂ) ^ r * (c : ℂ) ^ r) *
        (b ^ ((r : ℂ) * (z - 1)) * b ^ ((r : ℂ) * (-z - 1))) *
        ((RealJacquet.determinant P a : ℂ) * (RealJacquet.determinant Q a : ℂ)) *
        (Complex.I ^ pairPhasePower d e * Complex.I ^ pairPhasePower d e) := by ac_rfl
    _ = haarFactor a ^ r * (-1 : ℂ) ^ pairPhasePower d e := by
      rw [hD, mul_one, ← mul_pow, ← Complex.cpow_add _ _ hb,
        show (r : ℂ) * (z - 1) + (r : ℂ) * (-z - 1) = (r : ℂ) * (-2) by ring,
        Complex.cpow_nat_mul, ← mul_pow Complex.I Complex.I, Complex.I_mul_I, ← mul_pow,
        haarFactor, pow_two]
    _ = _ := by
      unfold signPhase
      have h := pairPhasePower_mod d e
      rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, signPow_mod (pairPhasePower d e),
        h, ← signPow_mod]
      dsimp only [r]
      ring_nf

private theorem signPhase_induced_eq (d : ComplexCharacterData) :
    signPhase (.induced d) = signPhase (.character (cLow d)) * signPhase (.character (cHigh d)) := by
  change (-1 : ℂ) ^ (d.weight.natAbs + 1) = (-1) ^ ((d.weight.natAbs + 1) % 2) * (-1) ^ (0 : ℕ)
  rw [pow_zero, mul_one, signPow_mod]

private theorem epsilonOpposite_refine (a : ℝˣ) (d e : RealBlock) (z : ℂ) :
    crossingProduct (fun c f => epsilonOpposite a (.character c) (.character f) z)
        (realBlockCharacters d) (realBlockCharacters e) =
      epsilonOpposite a d e z := by
  simp_rw [epsilonOpposite_eq]
  cases d <;> cases e <;>
    simp only [crossingProduct, realBlockCharacters, RealBlock.rank, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Nat.one_mul, pow_one, signPhase_induced_eq] <;>
    ring

private theorem swapScalar_eq (a : ℝˣ) (d e : RealBlock) (z : ℂ) :
    swapScalar a d e z = (realParameterSystem.pairEpsilon [d] [dual e] a z : ℂ) * gammaStep d e z := by
  rw [swapScalar, gammaStep, mul_div_assoc]

/-- Refining each real discrete-series block to its ordered character pair
preserves the product of the normalizing ratios for the two opposite swaps. -/
theorem swapScalar_refine (a : ℝˣ) (d e : RealBlock)
    (hd : ∀ x, d = .induced x → 0 < x.weight) (he : ∀ x, e = .induced x → 0 < x.weight)
    (z : ℂ) (hz : (difference d e z).im ≠ 0) :
    crossingProduct (fun c f => swapScalar a (.character c) (.character f) z *
        swapScalar a (.character f) (.character c) (-z))
        (realBlockCharacters d) (realBlockCharacters e) =
      swapScalar a d e z * swapScalar a e d (-z) := by
  have h (x y : RealBlock) : swapScalar a x y z * swapScalar a y x (-z) =
      epsilonOpposite a x y z * gammaOpposite x y z := by
    rw [swapScalar_eq, swapScalar_eq, epsilonOpposite, gammaOpposite]
    ac_rfl
  simp_rw [h]
  rw [crossingProduct_mul, epsilonOpposite_refine, gammaOpposite_refine d e hd he z hz]

/-- The opposite-swap scalar identity for real character refinements. -/
def RealDiscreteSwapRefinementScalarStatement : Prop :=
  ∀ (a : ℝˣ) (d e : RealBlock),
    (∀ x, d = .induced x → 0 < x.weight) → (∀ x, e = .induced x → 0 < x.weight) →
    ∀ z : ℂ, (difference d e z).im ≠ 0 →
      crossingProduct (fun c f => swapScalar a (.character c) (.character f) z *
          swapScalar a (.character f) (.character c) (-z))
          (realBlockCharacters d) (realBlockCharacters e) =
        swapScalar a d e z * swapScalar a e d (-z)

theorem realDiscreteSwapRefinementScalar : RealDiscreteSwapRefinementScalarStatement :=
  swapScalar_refine

end Langlands.NormalizedIntertwining.Archimedean.RealSwapRefinement
