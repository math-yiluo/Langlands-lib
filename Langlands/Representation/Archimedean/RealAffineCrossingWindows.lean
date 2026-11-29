import Langlands.Representation.Archimedean.RealAffineCharacterWord
import Langlands.Representation.Archimedean.RealRecurrentCrossingWords

/-! # Fourier windows under affine block crossings -/

noncomputable section

open Filter Langlands.LocalFactor.Archimedean
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealAffineCrossingWindows

open InductionStages RealBlockFrobeniusMap RealCharacterPair RealCharacterPairReducible
open RealAffineCharacterCrossing RealCharacterInducedSwap RealExponentDeformation
open RealRecurrentCrossingWords RealRegularizedCrossingSymbols
open RealCharacterInducedPushforward (fin2)
open RealInducedSwapRecurrent (Crossing FourCrossings)
open RealInducedSwapGeneric (expanded source target pairParity_comm)

theorem chA_twist (d : ComplexCharacterData) (u : ℂ) :
    chA (ComplexBlock.twist u d) = shiftCharacter u (chA d) := by
  unfold chA shiftCharacter
  change RealJacquetFrobenius.charData (fin2 (d.weight.natAbs + 1))
    (d.exponent + u + (d.weight.natAbs : ℂ) / 2) =
      RealJacquetFrobenius.charData (fin2 (d.weight.natAbs + 1))
        (d.exponent + (d.weight.natAbs : ℂ) / 2 + u)
  congr 1
  ring

theorem chB_twist (d : ComplexCharacterData) (u : ℂ) :
    chB (ComplexBlock.twist u d) = shiftCharacter u (chB d) := by
  unfold chB shiftCharacter
  change RealJacquetFrobenius.charData 0 (d.exponent + u - (d.weight.natAbs : ℂ) / 2) =
    RealJacquetFrobenius.charData 0 (d.exponent - (d.weight.natAbs : ℂ) / 2 + u)
  congr 1
  ring

/-- The affine symbol has the required recurrence at the shifted exponents. -/
theorem eventually_exists_crossing (a b : RealCharacterData) {s t : ℂ} (hst : s ≠ t) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      ∃ h : Crossing (shiftCharacter (z * s) a) (shiftCharacter (z * t) b),
        h.μ = crossingSymbol a b s t z := by
  filter_upwards [eventually_recurrent_symbol (a.exponent - b.exponent) (pairParity_eq a b)
    (sub_ne_zero.mpr hst)] with z hz
  refine ⟨⟨crossingSymbol a b s t z, ?_, ?_⟩, rfl⟩
  · simpa only [sigma0, show pairParity (shiftCharacter (z * t) b) (shiftCharacter (z * s) a) =
      pairParity a b from pairParity_comm b a] using
      symmetric_symbol (a.exponent - b.exponent) (pairParity_eq a b) (s - t) z
  · change RealBlockMultiplier.IsRecurrent
      ((a.exponent + z * s) - (b.exponent + z * t) + 1) (pairParity b a)
      (crossingSymbol a b s t z)
    rw [pairParity_comm b a, show a.exponent + z * s - (b.exponent + z * t) + 1 =
      a.exponent - b.exponent + (s - t) * z + 1 by ring]
    exact hz

variable {n : ℕ}

theorem shiftedBlocks_append (xs ys : List (RealBlock × ℂ)) (z : ℂ) :
    shiftedBlocks (xs ++ ys) z = shiftedBlocks xs z ++ shiftedBlocks ys z := by
  simp only [shiftedBlocks, List.map_append]

private theorem stageShift (pre mid post : List (RealBlock × ℂ)) (z : ℂ)
    (h : realRank (pre.map Prod.fst) + realRank (mid.map Prod.fst) +
      realRank (post.map Prod.fst) = n) :
    IsExponentShift n (pre.map Prod.fst ++ mid.map Prod.fst ++ post.map Prod.fst)
      (shiftedBlocks pre z ++ shiftedBlocks mid z ++ shiftedBlocks post z)
      (fun i => positionSlope (pre ++ mid ++ post) i) z := by
  simpa only [List.map_append, shiftedBlocks_append] using
    isExponentShift_shiftedBlocks (pre ++ mid ++ post)
      (by simpa only [List.map_append, realRank_append', Nat.add_assoc] using h) z

private theorem mem_of_shifted_word {ds es ds' es' xs ys xs' ys' : List RealBlock}
    {a b : Fin n → ℂ} {z : ℂ}
    (ha : IsExponentShift n ds ds' a z) (hb : IsExponentShift n es es' b z)
    (w : FrobeniusWord n xs ys) (w' : FrobeniusWord n xs' ys') (hw : w.symbols = w'.symbols)
    (hi : KFin n ds ≤ KFin n xs) (ho : KFin n es ≤ KFin n ys)
    (hi' : KFin n ds' ≤ KFin n xs')
    (hmem : ∀ f : KFin n ds',
      (w'.toLinearMap (Submodule.inclusion hi' f) : Langlands.GeneralLinear n ℝ → ℂ) ∈ KFin n es')
    (f : KFin n ds) :
    (w.toLinearMap (Submodule.inclusion hi f) : Langlands.GeneralLinear n ℝ → ℂ) ∈ KFin n es := by
  let f' := ha.compactEquiv f
  let g' : KFin n es' := ⟨_, hmem f'⟩
  let g := hb.compactEquiv.symm g'
  have hfg := compactEquiv_eqOn ha.rank ha.rank' ha.forward ha.backward f
  have hgg := compactEquiv_symm_eqOn hb.rank hb.rank' hb.forward hb.backward g'
  have hwg := w.eqOn_of_symbols w' hw
    (f := Submodule.inclusion hi f) (g := Submodule.inclusion hi' f') hfg
  have heq : Submodule.inclusion ho g = w.toLinearMap (Submodule.inclusion hi f) :=
    ext_of_eqOn (hgg.trans hwg)
  rw [← heq]
  exact g.2

section Mixed

variable (c : RealCharacterData) (d : ComplexCharacterData) (s t : ℂ)

abbrev markedCharacterFirst : List (RealBlock × ℂ) :=
  [(.character c, s), (.character (chA d), t), (.character (chB d), t)]

abbrev markedInducedFirst : List (RealBlock × ℂ) :=
  [(.character (chA d), t), (.character (chB d), t), (.character c, s)]

/-- Move a character past the two position characters of the induced block. -/
def characterFirstCrossings (hst : s ≠ t) :
    CharacterWord 3 (markedCharacterFirst c d s t) (markedInducedFirst c d s t) :=
  .cons (p := []) (q := [(.character (chB d), t)]) (a := c) (b := chA d) rfl hst
    (.cons (p := [(.character (chA d), t)]) (q := []) (a := c) (b := chB d) rfl hst (.nil _ rfl))

/-- The oriented Frobenius factors moving the character past the induced block. -/
abbrev fixedCharacterFirstWord (hst : s ≠ t) (z : ℂ) : FrobeniusWord 3 (lP c d) (lQ c d) :=
  (characterFirstCrossings c d s t hst).toFrobeniusWord z

/-- The opposite oriented Frobenius factors in reverse order. -/
abbrev fixedInducedFirstWord (hst : s ≠ t) (z : ℂ) : FrobeniusWord 3 (lQ c d) (lP c d) :=
  (characterFirstCrossings c d s t hst).reverse.toFrobeniusWord z

variable (pre post : List (RealBlock × ℂ))

local notation "P" => pre.map Prod.fst
local notation "Q" => post.map Prod.fst

theorem eventually_fixedCharacterFirstWord_mem (hst : s ≠ t)
    (hn : realRank P + 3 + realRank Q = n) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ f : KFin n (P ++ lCD c d ++ Q),
      (((fixedCharacterFirstWord c d s t hst z).inStages P Q hn rfl).toLinearMap
        (Submodule.inclusion (characterFirst_le_expanded_inStages c d P Q) f) :
          Langlands.GeneralLinear n ℝ → ℂ) ∈ KFin n (P ++ lDC c d ++ Q) := by
  filter_upwards [eventually_exists_crossing c (chA d) hst,
    eventually_exists_crossing c (chB d) hst] with z hA hB f
  let c' := shiftCharacter (z * s) c
  let d' := ComplexBlock.twist (z * t) d
  obtain ⟨u, hu⟩ : ∃ h : Crossing c' (chA d'), h.μ = crossingSymbol c (chA d) s t z := by
    rw [show chA d' = shiftCharacter (z * t) (chA d) from chA_twist d _]
    exact hA
  obtain ⟨v, hv⟩ : ∃ h : Crossing c' (chB d'), h.μ = crossingSymbol c (chB d) s t z := by
    rw [show chB d' = shiftCharacter (z * t) (chB d) from chB_twist d _]
    exact hB
  have hn' : realRank (shiftedBlocks pre z) + 3 + realRank (shiftedBlocks post z) = n := by
    simpa only [realRank_shiftedBlocks] using hn
  refine mem_of_shifted_word
    (stageShift pre [(.character c, s), (.induced d, t)] post z hn)
    (stageShift pre [(.induced d, t), (.character c, s)] post z hn)
    ((fixedCharacterFirstWord c d s t hst z).inStages P Q hn rfl)
    ((characterFirstWord c' d' u v).inStages (shiftedBlocks pre z) (shiftedBlocks post z) hn' rfl)
    ?_ (characterFirst_le_expanded_inStages c d P Q) (inducedFirst_le_expanded_inStages c d P Q)
    (characterFirst_le_expanded_inStages c' d' (shiftedBlocks pre z) (shiftedBlocks post z))
    (characterFirstWord_inStages_mem c' d' _ _ hn' u v) f
  simp only [FrobeniusWord.symbols_inStages, realRank_shiftedBlocks, fixedCharacterFirstWord,
    characterFirstWord, FrobeniusWord.symbols, hu, hv]
  rfl

theorem eventually_fixedInducedFirstWord_mem (hst : s ≠ t)
    (hn : realRank P + 3 + realRank Q = n) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ f : KFin n (P ++ lDC c d ++ Q),
      (((fixedInducedFirstWord c d s t hst z).inStages P Q hn rfl).toLinearMap
        (Submodule.inclusion (inducedFirst_le_expanded_inStages c d P Q) f) :
          Langlands.GeneralLinear n ℝ → ℂ) ∈ KFin n (P ++ lCD c d ++ Q) := by
  filter_upwards [eventually_exists_crossing (chB d) c hst.symm,
    eventually_exists_crossing (chA d) c hst.symm] with z hB hA f
  let c' := shiftCharacter (z * s) c
  let d' := ComplexBlock.twist (z * t) d
  obtain ⟨u, hu⟩ : ∃ h : Crossing (chB d') c', h.μ = crossingSymbol (chB d) c t s z := by
    rw [show chB d' = shiftCharacter (z * t) (chB d) from chB_twist d _]
    exact hB
  obtain ⟨v, hv⟩ : ∃ h : Crossing (chA d') c', h.μ = crossingSymbol (chA d) c t s z := by
    rw [show chA d' = shiftCharacter (z * t) (chA d) from chA_twist d _]
    exact hA
  have hn' : realRank (shiftedBlocks pre z) + 3 + realRank (shiftedBlocks post z) = n := by
    simpa only [realRank_shiftedBlocks] using hn
  refine mem_of_shifted_word
    (stageShift pre [(.induced d, t), (.character c, s)] post z hn)
    (stageShift pre [(.character c, s), (.induced d, t)] post z hn)
    ((fixedInducedFirstWord c d s t hst z).inStages P Q hn rfl)
    ((inducedFirstWord c' d' u v).inStages (shiftedBlocks pre z) (shiftedBlocks post z) hn' rfl)
    ?_ (inducedFirst_le_expanded_inStages c d P Q) (characterFirst_le_expanded_inStages c d P Q)
    (inducedFirst_le_expanded_inStages c' d' (shiftedBlocks pre z) (shiftedBlocks post z))
    (inducedFirstWord_inStages_mem c' d' _ _ hn' u v) f
  simp only [FrobeniusWord.symbols_inStages, realRank_shiftedBlocks, fixedInducedFirstWord,
    inducedFirstWord, FrobeniusWord.symbols, hu, hv]
  rfl

end Mixed

section InducedPair

variable (d e : ComplexCharacterData) (s t : ℂ)

abbrev markedInducedPair : List (RealBlock × ℂ) :=
  [(.character (chA d), s), (.character (chB d), s), (.character (chA e), t), (.character (chB e), t)]

/-- Move two induced blocks past each other in their four position characters. -/
def inducedPairCrossings (hst : s ≠ t) :
    CharacterWord 4 (markedInducedPair d e s t) (markedInducedPair e d t s) :=
  .cons (p := [(.character (chA d), s)]) (q := [(.character (chB e), t)])
    (a := chB d) (b := chA e) rfl hst
    (.cons (p := []) (q := [(.character (chB d), s), (.character (chB e), t)])
      (a := chA d) (b := chA e) rfl hst
    (.cons (p := [(.character (chA e), t), (.character (chA d), s)]) (q := [])
      (a := chB d) (b := chB e) rfl hst
    (.cons (p := [(.character (chA e), t)]) (q := [(.character (chB d), s)])
      (a := chA d) (b := chB e) rfl hst (.nil _ rfl))))

/-- The oriented Frobenius factors moving the first induced block past the second. -/
abbrev fixedInducedPairWord (hst : s ≠ t) (z : ℂ) :
    FrobeniusWord 4 (expanded d e) (expanded e d) :=
  (inducedPairCrossings d e s t hst).toFrobeniusWord z

/-- Use the opposite order for the middle two crossings of the pair. -/
abbrev fixedInducedPairWord' (hst : s ≠ t) (z : ℂ) :
    FrobeniusWord 4 (expanded d e) (expanded e d) :=
  (inducedPairCrossings e d t s hst.symm).reverse.toFrobeniusWord z

variable (pre post : List (RealBlock × ℂ))

local notation "P" => pre.map Prod.fst
local notation "Q" => post.map Prod.fst

/-- Both orders of the middle crossings have the target induction windows
on the fixed compact models near the deformation origin. -/
def RealAffineInducedPairLandingStatement (hst : s ≠ t)
    (hn : realRank P + 4 + realRank Q = n) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), ∀ f : KFin n (P ++ source d e ++ Q),
    (((fixedInducedPairWord d e s t hst z).inStages P Q hn rfl).toLinearMap
      (Submodule.inclusion (inducedPair_le_expanded_inStages P Q d e) f) :
        Langlands.GeneralLinear n ℝ → ℂ) ∈ KFin n (P ++ target d e ++ Q) ∧
    (((fixedInducedPairWord' d e s t hst z).inStages P Q hn rfl).toLinearMap
      (Submodule.inclusion (inducedPair_le_expanded_inStages P Q d e) f) :
        Langlands.GeneralLinear n ℝ → ℂ) ∈ KFin n (P ++ target d e ++ Q)

theorem realAffineInducedPairLanding (hst : s ≠ t) (hn : realRank P + 4 + realRank Q = n) :
    RealAffineInducedPairLandingStatement d e s t pre post hst hn := by
  filter_upwards [eventually_exists_crossing (chB d) (chA e) hst,
    eventually_exists_crossing (chA d) (chA e) hst, eventually_exists_crossing (chB d) (chB e) hst,
    eventually_exists_crossing (chA d) (chB e) hst] with z hbc hac hbd had f
  let d' := ComplexBlock.twist (z * s) d
  let e' := ComplexBlock.twist (z * t) e
  obtain ⟨bc, hbc⟩ : ∃ h : Crossing (chB d') (chA e'),
      h.μ = crossingSymbol (chB d) (chA e) s t z := by
    rw [show chB d' = shiftCharacter (z * s) (chB d) from chB_twist d _,
      show chA e' = shiftCharacter (z * t) (chA e) from chA_twist e _]
    exact hbc
  obtain ⟨ac, hac⟩ : ∃ h : Crossing (chA d') (chA e'),
      h.μ = crossingSymbol (chA d) (chA e) s t z := by
    rw [show chA d' = shiftCharacter (z * s) (chA d) from chA_twist d _,
      show chA e' = shiftCharacter (z * t) (chA e) from chA_twist e _]
    exact hac
  obtain ⟨bd, hbd⟩ : ∃ h : Crossing (chB d') (chB e'),
      h.μ = crossingSymbol (chB d) (chB e) s t z := by
    rw [show chB d' = shiftCharacter (z * s) (chB d) from chB_twist d _,
      show chB e' = shiftCharacter (z * t) (chB e) from chB_twist e _]
    exact hbd
  obtain ⟨ad, had⟩ : ∃ h : Crossing (chA d') (chB e'),
      h.μ = crossingSymbol (chA d) (chB e) s t z := by
    rw [show chA d' = shiftCharacter (z * s) (chA d) from chA_twist d _,
      show chB e' = shiftCharacter (z * t) (chB e) from chB_twist e _]
    exact had
  let h : FourCrossings d' e' := ⟨bc, ac, bd, ad⟩
  let P' := shiftedBlocks pre z
  let Q' := shiftedBlocks post z
  have hn' : realRank P' + 4 + realRank Q' = n := by
    simpa only [P', Q', realRank_shiftedBlocks] using hn
  let hd := stageShift pre [(.induced d, s), (.induced e, t)] post z hn
  let he := stageShift pre [(.induced e, t), (.induced d, s)] post z hn
  constructor
  · refine mem_of_shifted_word hd he ((fixedInducedPairWord d e s t hst z).inStages P Q hn rfl)
      ((inducedPairWord d' e' h).inStages P' Q' hn' rfl) ?_
      (inducedPair_le_expanded_inStages P Q d e) (inducedPair_le_expanded_inStages P Q e d)
      (inducedPair_le_expanded_inStages P' Q' d' e')
      (realRecurrentInducedPairLanding P' Q' d' e' hn' h) f
    simp only [FrobeniusWord.symbols_inStages, P', realRank_shiftedBlocks, fixedInducedPairWord,
      inducedPairWord, FrobeniusWord.symbols, h, hbc, hac, hbd, had]
    rfl
  · refine mem_of_shifted_word hd he ((fixedInducedPairWord' d e s t hst z).inStages P Q hn rfl)
      ((inducedPairWord' d' e' h).inStages P' Q' hn' rfl) ?_
      (inducedPair_le_expanded_inStages P Q d e) (inducedPair_le_expanded_inStages P Q e d)
      (inducedPair_le_expanded_inStages P' Q' d' e')
      (inducedPairWord'_inStages_mem P' Q' d' e' hn' h) f
    simp only [FrobeniusWord.symbols_inStages, P', realRank_shiftedBlocks, fixedInducedPairWord',
      inducedPairWord', FrobeniusWord.symbols, h, hbc, hac, hbd, had]
    rfl

end InducedPair
end Langlands.Archimedean.RealAffineCrossingWindows
