import Batteries.Tactic.OpenPrivate
import Langlands.Representation.NormalizedIntertwining.IntertwiningTwistedBlockMaps
import Langlands.Representation.Shahidi.LeviJacquetPairStageTransport

/-! # The coarse exchange in the literal pair model -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory NormalizedIntertwining
  Parabolic Whittaker

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
open private twistedPairBlockEquiv
  from Langlands.Representation.Shahidi.LeviJacquetPairFunctionalTransport

private theorem productEquiv_apply_eq_twistedBlockMap {N : ℕ} (D : BlockShape N)
    {π : Blocks.{uF, uV} T D} {ξ : Blocks.{uF, uW} T D} {s t : Fin D.length → ℂ}
    (e : ∀ i, (twistedBlocks T D π s i).representation.Equiv
      (twistedBlocks T D ξ t i).representation)
    (f : induced T D π s) :
    (T).normalizedProductInducedEquiv D e f =
      inducedTwistedBlockMap (B := D) (π := π) (ξ := ξ) (s := s) (t := t)
        (fun i => (e i).toIntertwiningMap) f := rfl

variable {m n : ℕ}

/-- The literal normalized product of two smooth factors as a smooth representation. -/
abbrev twoBlockProductSmoothRep
    (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
    (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier)) :
    SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + 1 + (n + 1)) F.Carrier) :=
  SmoothRep.of (twoBlockInduced F m n A.representation B.representation)
    ((T).isSmooth_normalizedProductInduced (twoBlockShape m n)
      (pairFamily A.representation B.representation))

section Pair

variable (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier)) (s : ℂ)

local notation "D" => twoBlockShape m n
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) A B
local notation "z" => (![s, 0] : Fin 2 → ℂ)

private def pairSecondZeroTwistEquiv :
    ∀ i : Fin 2, (pairFamily (factorTwist F T A s).representation
      (factorTwist F T B 0).representation i).Equiv
        (pairFamily (factorTwist F T A s).representation B.representation i) :=
  Fin.cases (Representation.Equiv.refl _)
    (Fin.cases (zeroTwistEquiv T («D» := D) πAB 1) finZeroElim)

private def mixedTwistPairFactors :
    ∀ i : Fin 2, (twistedBlocks T D πAB z i).representation.Equiv
      (pairFamily (factorTwist F T A s).representation B.representation i) :=
  fun i => (twistedPairBlockEquiv A B z i).trans (pairSecondZeroTwistEquiv F A B s i)

end Pair

section CoarseExchange

variable {a b c : ℕ}
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w" => Equiv.swap (0 : Fin 2) 1
local notation "D_w" => permutedShape D w
local notation "z" => (![s₁, 0] : Fin 2 → ℂ)

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "u" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "Y" => innerBlocks T D S δ u
local notation "BC" => twoBlockProductSmoothRep F («m» := b) («n» := c)
  (factorTwist F T (d := b + 1) σ₂ s₂) (factorTwist F T (d := c + 1) σ₃ s₃)
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos a)
  (Nat.succ_pos (b + 1 + c)) σ₁ BC

set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => lastPairStagesFactors.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃
local notation "R" => mixedTwistPairFactors F (m := a) (n := b + 1 + c) σ₁ BC s₁

local notation "YSrc" => induced T D Y 0
local notation "YTgt" => induced T D_w (permutedBlocks w Y) (permutedParameter w 0)
local notation "PairSrc" => induced T D πAB z
local notation "PairTgt" => induced T D_w (permutedBlocks w πAB) (permutedParameter w z)

set_option maxHeartbeats 1500000 in
/-- The slot equivalences for the exchange of the singleton with the inner pair. -/
def firstPastPairCoarsePairFactors :
    ∀ i : Fin 2, (twistedBlocks T D Y 0 i).representation.Equiv
      (twistedBlocks T D πAB z i).representation :=
  fun i => ((zeroTwistEquiv T Y i).trans (P i)).trans (R i).symm

set_option hygiene false in
set_option quotPrecheck false in
local notation "E" => firstPastPairCoarsePairFactors.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃

/-- The source equivalence of the exchange in the two-parameter pair model. -/
def firstPastPairCoarsePairSource : (YSrc).representation.Equiv (PairSrc).representation :=
  (T).normalizedProductInducedEquiv D E

/-- The target equivalence of the exchange in the permuted pair model. -/
def firstPastPairCoarsePairTarget : (YTgt).representation.Equiv (PairTgt).representation :=
  (T).normalizedProductInducedEquiv D_w (fun i => E (w⁻¹ i))

set_option hygiene false in
set_option quotPrecheck false in
local notation "Eₛ" => firstPastPairCoarsePairSource.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "Eₜ" => firstPastPairCoarsePairTarget.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 1500000 in
/-- The standard integral commutes with the identification with the literal pair. -/
theorem firstPastPairCoarsePairIntegral
    (ν : AdditiveHaarMeasure F.Carrier)
    {L : InducedMap T D Y 0 (permutedBlocks w Y) (permutedParameter w 0)}
    {M : InducedMap T D πAB z (permutedBlocks w πAB) (permutedParameter w z)}
    (hL : IsIntertwiningIntegral («T» := T) (B := D) ν.measure w Y 0 L)
    (hM : IsIntertwiningIntegral («T» := T) (B := D) ν.measure w πAB z M)
    (f : YSrc) :
    Eₜ (L f) = M (Eₛ f) := by
  have ht := productEquiv_apply_eq_twistedBlockMap F D_w
    (π := permutedBlocks w Y) (ξ := permutedBlocks w πAB)
    (s := permutedParameter w 0) (t := permutedParameter w z) (fun i => E (w⁻¹ i)) (L f)
  with_reducible_and_instances
    have hs := productEquiv_apply_eq_twistedBlockMap F D
      (π := Y) (ξ := πAB) (s := 0) (t := z) E f
    have h := IsIntertwiningIntegral.congr_of_twistedBlockMaps («T» := T) (B := D)
      (π := Y) (ξ := πAB) (s := 0) (t := z) ν w
      (fun i => (E i).toIntertwiningMap) hL hM f
    delta firstPastPairCoarsePairSource firstPastPairCoarsePairTarget
    exact ht.trans (h.trans (congrArg (fun x => M x) hs.symm))

end CoarseExchange

end Langlands.Shahidi
