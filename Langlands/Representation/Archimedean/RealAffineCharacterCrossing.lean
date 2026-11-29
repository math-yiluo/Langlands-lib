import Langlands.Representation.Archimedean.RealAffineCompactFamily
import Langlands.Representation.Archimedean.RealRegularizedCrossingSymbols

/-! # Regularized affine crossings of two real character blocks -/

noncomputable section

open Filter Langlands.LocalFactor.Archimedean
open scoped TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealAffineCharacterCrossing

open GramFormula RealBlockFrobeniusMap RealBlockJacquet RealBlockMultiplier
open RealBlockPosition RealCharacterPair RealCharacterPairReducible
open RealExponentDeformation RealRegularizedCrossingSymbols

abbrev markedPair (pre post : List (RealBlock × ℂ)) (a b : RealCharacterData) (s t : ℂ) :
    List (RealBlock × ℂ) :=
  pre ++ (.character a, s) :: (.character b, t) :: post

abbrev blocks (pre post : List (RealBlock × ℂ)) (a b : RealCharacterData) : List RealBlock :=
  pre.map Prod.fst ++ .character a :: .character b :: post.map Prod.fst

theorem rank_swap {n : ℕ} {pre post : List (RealBlock × ℂ)} {a b : RealCharacterData}
    (hn : realRank (blocks pre post a b) = n) : realRank (blocks pre post b a) = n := by
  simpa [dc] using realRank_dc_mid hn

private theorem data_swap_of_symmetric {n : ℕ} {pre post : List RealBlock}
    {a b : RealCharacterData} {μ : ℤ → ℂ}
    (hn : realRank (pre ++ .character a :: .character b :: post) = n)
    (hs : IsSymmetric (pairParity a b) (sigma0 a b) μ) :
    IsBlockFrobData n (pre ++ .character a :: .character b :: post)
      (pre ++ .character b :: .character a :: post) (realRank pre) (pairParity a b)
      (sigma0 a b) μ := by
  have hn' : realRank (pre ++ .character b :: .character a :: post) = n := by
    simpa [dc] using realRank_dc_mid hn
  have hsym : IsSymmetric (pairParity b a) (sigma0 b a) μ := by
    simpa only [sigma0, RealInducedSwapGeneric.pairParity_comm b a] using hs
  simpa only [dc, sigma0, RealInducedSwapGeneric.pairParity_comm b a,
    List.append_assoc, List.cons_append, List.nil_append] using data_swap hn' hsym

variable {n : ℕ} {pre post : List (RealBlock × ℂ)} {a b : RealCharacterData} {s t : ℂ}

/-- The regularized mode symbol for this oriented crossing. -/
abbrev crossingSymbol (a b : RealCharacterData) (s t z : ℂ) : ℤ → ℂ :=
  symbol (a.exponent - b.exponent) (pairParity a b) (s - t) z

theorem crossingData (hn : realRank (blocks pre post a b) = n) (s t z : ℂ) :
    IsBlockFrobData n (blocks pre post a b) (blocks pre post b a)
      (realRank (pre.map Prod.fst)) (pairParity a b) (sigma0 a b) (crossingSymbol a b s t z) :=
  data_swap_of_symmetric hn (symmetric_symbol _ (pairParity_eq a b) _ _)

/-- The regularized crossing acting on the fixed compact models. -/
def crossing (hn : realRank (blocks pre post a b) = n) (s t z : ℂ) :
    KF n (blocks pre post a b) →ₗ[ℂ] KF n (blocks pre post b a) :=
  blockFrobMap (crossingData hn s t z)

theorem crossing_map_compact (hn : realRank (blocks pre post a b) = n) (s t z : ℂ)
    (k : Matrix.unitaryGroup (Fin n) ℝ) (f : KF n (blocks pre post a b)) :
    crossing hn s t z (realStandardRep n (blocks pre post a b) k f) =
      realStandardRep n (blocks pre post b a) k (crossing hn s t z f) :=
  blockFrobMap_rightTranslation (crossingData hn s t z) k f

/-- The marked family has the prescribed position slopes at every parameter. -/
theorem exponentShift (hn : realRank (blocks pre post a b) = n) (s t z : ℂ) :
    IsExponentShift n (blocks pre post a b) (shiftedBlocks (markedPair pre post a b s t) z)
      (fun i => positionSlope (markedPair pre post a b s t) i) z := by
  simpa only [markedPair, blocks, List.map_append, List.map_cons] using
    isExponentShift_shiftedBlocks (markedPair pre post a b s t)
      (by simpa only [markedPair, blocks, List.map_append, List.map_cons] using hn) z

/-- Change a real character's exponent by the prescribed amount. -/
abbrev shiftCharacter (z : ℂ) (a : RealCharacterData) : RealCharacterData :=
  RealJacquetFrobenius.charData a.parity (a.exponent + z)

private theorem shiftedBlocks_pair (pre post : List (RealBlock × ℂ)) (a b : RealCharacterData)
    (s t z : ℂ) :
    shiftedBlocks (markedPair pre post a b s t) z =
      shiftedBlocks pre z ++ .character (shiftCharacter (z * s) a) ::
        .character (shiftCharacter (z * t) b) :: shiftedBlocks post z := by
  simp only [markedPair, shiftedBlocks, List.map_append, List.map_cons, shiftBlock]

private theorem shifted_crossingData (hn : realRank (blocks pre post a b) = n) (s t z : ℂ) :
    IsBlockFrobData n (shiftedBlocks (markedPair pre post a b s t) z)
      (shiftedBlocks (markedPair pre post b a t s) z)
      (realRank (pre.map Prod.fst)) (pairParity a b) (sigma0 a b) (crossingSymbol a b s t z) := by
  have hr := (exponentShift hn s t z).rank'
  rw [shiftedBlocks_pair] at hr
  have he : pairParity (shiftCharacter (z * s) a) (shiftCharacter (z * t) b) =
      pairParity a b := rfl
  have hs : IsSymmetric (pairParity (shiftCharacter (z * s) a) (shiftCharacter (z * t) b))
      (sigma0 (shiftCharacter (z * s) a) (shiftCharacter (z * t) b)) (crossingSymbol a b s t z) := by
    simpa only [sigma0, he] using
      symmetric_symbol (a.exponent - b.exponent) (pairParity_eq a b) (s - t) z
  simpa only [shiftedBlocks_pair, realRank_shiftedBlocks, sigma0, he] using
    data_swap_of_symmetric hr hs

private theorem positionDifference_shifted (pre post : List (RealBlock × ℂ))
    (a b : RealCharacterData) (s t z : ℂ) :
    let ds := shiftedBlocks (markedPair pre post a b s t) z
    let p := realRank (pre.map Prod.fst)
    realPositionExponent ds p - realPositionExponent ds (p + 1) =
      a.exponent - b.exponent + (s - t) * z := by
  dsimp only
  let ws : List RealBlock := [.character (shiftCharacter (z * s) a),
    .character (shiftCharacter (z * t) b)]
  rw [shiftedBlocks_pair, ← realRank_shiftedBlocks pre z,
    ← mid_pair (shiftedBlocks pre z) (shiftedBlocks post z)]
  have h0 := realPositionExponent_mid (shiftedBlocks pre z) ws (shiftedBlocks post z)
    (j := 0) (by change 0 < 2; decide)
  rw [add_zero] at h0
  rw [h0, realPositionExponent_mid (shiftedBlocks pre z) ws (shiftedBlocks post z)
    (j := 1) (by change 1 < 2; decide)]
  change (a.exponent + z * s) - (b.exponent + z * t) = _
  ring

/-- The regularized scalar crossing intertwines the affine Lie action on the
fixed compact models throughout a neighborhood of zero. -/
def RealAffineCharacterCrossingStatement : Prop :=
  ∀ (hn : realRank (blocks pre post a b) = n), s ≠ t →
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (X : Matrix (Fin n) (Fin n) ℝ) (f : KF n (blocks pre post a b)),
      crossing hn s t z
        (realStandardLie n (blocks pre post a b) (1 ⊗ₜ X) f +
          z • lieIncrement (exponentShift hn s t 1) X f) =
      realStandardLie n (blocks pre post b a) (1 ⊗ₜ X) (crossing hn s t z f) +
        z • lieIncrement (exponentShift (rank_swap hn) t s 1) X (crossing hn s t z f)

theorem realAffineCharacterCrossing :
    RealAffineCharacterCrossingStatement (n := n) (pre := pre) (post := post)
      (a := a) (b := b) (s := s) (t := t) := by
  intro hn hst
  filter_upwards [eventually_recurrent_symbol (a.exponent - b.exponent) (pairParity_eq a b)
    (sub_ne_zero.mpr hst)] with z hz X f
  have hrec : IsRecurrent
      (realPositionExponent (shiftedBlocks (markedPair pre post a b s t) z)
          (realRank (pre.map Prod.fst)) -
        realPositionExponent (shiftedBlocks (markedPair pre post a b s t) z)
          (realRank (pre.map Prod.fst) + 1) + 1) (pairParity a b) (crossingSymbol a b s t z) := by
    rwa [positionDifference_shifted]
  exact realAffineCompactFamily (exponentShift hn s t z) (exponentShift (rank_swap hn) t s z)
    (exponentShift hn s t 1) (exponentShift (rank_swap hn) t s 1)
    (crossingData hn s t z) (shifted_crossingData hn s t z) hrec X f

/-- The two oriented denominator-removal orders add to the scalar order of
the reciprocal composite. -/
def crossingOrder (a b : RealCharacterData) : ℕ :=
  poleOrder (a.exponent - b.exponent) (pairParity a b) +
    poleOrder (b.exponent - a.exponent) (pairParity b a)

theorem crossingOrder_comm (a b : RealCharacterData) : crossingOrder a b = crossingOrder b a :=
  Nat.add_comm _ _

private theorem eventually_multiply_opposite (ν : ℂ) (ε : ℤ) {b : ℂ} (hb : b ≠ 0) :
    ∀ᶠ z in 𝓝 0, ∀ j : ℤ, Even (j - ε) →
      symbol (-ν) ε (-b) z j * symbol ν ε b z j =
        z ^ (poleOrder ν ε + poleOrder (-ν) ε) := by
  filter_upwards [eventually_generic ν ε hb] with z hz j hj
  by_cases hzero : z = 0
  · subst z
    exact (eventually_symbol_mul_opposite ν ε hb hj).self_of_nhds
  rw [symbol_eq_scaled_generic _ _ (neg_ne_zero.mpr hb) hzero hj,
    symbol_eq_scaled_generic _ _ hb hzero hj,
    show -ν + -b * z = -(ν + b * z) by ring, pow_add]
  calc
    _ = (z ^ poleOrder ν ε * z ^ poleOrder (-ν) ε) *
        (genericMultiplier (ν + b * z) ε j * genericMultiplier (-(ν + b * z)) ε j) := by ring
    _ = _ := by rw [genericMultiplier_mul_neg (hz hzero), mul_one]

/-- The opposite scalar crossing is a scaled inverse, with the same
neighborhood of validity for every input vector. -/
theorem eventually_crossing_comp_opposite (hn : realRank (blocks pre post a b) = n)
    (hst : s ≠ t) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (crossing (rank_swap hn) t s z).comp (crossing hn s t z) =
      (z ^ crossingOrder a b) • LinearMap.id := by
  filter_upwards [eventually_multiply_opposite (a.exponent - b.exponent) (pairParity a b)
    (sub_ne_zero.mpr hst)] with z hz
  have hsym := RealInducedSwapGeneric.pairParity_comm b a
  have hν : b.exponent - a.exponent = -(a.exponent - b.exponent) := by ring
  have hst' : t - s = -(s - t) := by ring
  let h := crossingData hn s t z
  let h' := crossingData (rank_swap hn) t s z
  ext f : 1
  refine eq_of_blockFourierCoefficient_eq h.lt fun j k hk => ?_
  change blockFourierCoefficient n (realRank (pre.map Prod.fst)) j
      (blockFrobMap h' (blockFrobMap h f)) k =
    blockFourierCoefficient n (realRank (pre.map Prod.fst)) j
      ((z ^ crossingOrder a b) • f) k
  rw [blockFourierCoefficient_blockFrobMap h' _ hk, blockFourierCoefficient_blockFrobMap h _ hk,
    blockFourierCoefficient_smul, ← mul_assoc]
  by_cases hj : Even (j - pairParity a b)
  · simp only [crossingSymbol, crossingOrder, hsym, hν, hst']
    rw [hz j hj]
  · rw [blockFourierCoefficient_eq_zero_of_not_even h.lt h.par f hj k, mul_zero, mul_zero]

end Langlands.Archimedean.RealAffineCharacterCrossing
