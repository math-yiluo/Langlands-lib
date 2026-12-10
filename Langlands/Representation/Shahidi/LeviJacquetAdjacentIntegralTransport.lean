import Langlands.Representation.Shahidi.LeviJacquetFlatLastSwapTarget

/-! # Transport of the second adjacent integral in a coarse exchange -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory

universe uF uV

/-- Equal rank and inducing data transport a standard integral, preserving
its values on the corresponding induced sections. -/
theorem exists_intertwiningIntegral_of_rankShape_heq
    {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
    [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    {N N' : ℕ} (hN : N = N') {B : BlockShape N} {B' : BlockShape N'} (hB : HEq B B')
    {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'} (hπ : HEq π π')
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} (hs : HEq s s')
    {w : Equiv.Perm (Fin B.length)} {w' : Equiv.Perm (Fin B'.length)} (hw : HEq w w')
    (A : InducedMap T B π s (permutedBlocks w π) (permutedParameter w s))
    (hA : IsIntertwiningIntegral («T» := T) (B := B) μ w π s A) :
    ∃ A' : InducedMap T B' π' s' (permutedBlocks w' π') (permutedParameter w' s'),
      IsIntertwiningIntegral («T» := T) (B := B') μ w' π' s' A' ∧
      ∀ (f : induced T B π s) (f' : induced T B' π' s'), HEq f f' → HEq (A f) (A' f') := by
  subst N'
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hw
  refine ⟨A, hA, ?_⟩
  intro f f' hf
  obtain rfl := eq_of_heq hf
  rfl

end Langlands.NormalizedIntertwining

namespace Langlands.Shahidi

open GeneralLinear Geometric MeasureTheory NormalizedIntertwining Parabolic Whittaker

universe uF uV

/-- The two parenthesized total ranks before the first swap and after
regrouping its target. -/
theorem firstPastPairRank (a b c : ℕ) :
    (a + 1 + b) + 1 + (c + 1) = b + 1 + ((a + 1 + c) + 1) :=
  (firstPairSwapRank a b c).trans (Nat.add_assoc b.succ a.succ c.succ)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a.succ F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b.succ F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear c.succ F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "D₁" => twoBlockShape (a + 1 + b) c
local notation "S₁" => rightRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "Q₁" => BlockShape.flatten D₁ S₁
local notation "w₁" => blockDiagonalPermutation D₁ S₁
  (firstPairSwapFamily a.succ b.succ c.succ (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c))

local notation "D₂" => twoBlockShape b (a + 1 + c)
local notation "S₂" => leftRefinement b.succ a.succ c.succ
  (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c)
local notation "Q₂" => BlockShape.flatten D₂ S₂
local notation "w₂" => blockDiagonalPermutation D₂ S₂
  (lastPairSwapFamily b.succ a.succ c.succ (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c))

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ₁" => flattenedSmoothFamily F T D₁ S₁
  (firstPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃)
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ₂" => flattenedSmoothFamily F T D₂ S₂
  (lastPairStagesBlocks.{uF, uV} F T (a := b) (b := a) (c := c) σ₂ σ₁ σ₃)
local notation "z₁" => flatParameter D₁ S₁ (firstPairStagesParameters
  (a := a) (b := b) (c := c) s₁ s₂ s₃)
local notation "z₂" => flatParameter D₂ S₂ (lastPairStagesParameters
  (a := b) (b := a) (c := c) s₂ s₁ s₃)

local notation "Q₁'" => permutedShape Q₁ w₁
local notation "δ₁'" => permutedBlocks (B := Q₁) w₁ δ₁
local notation "z₁'" => permutedParameter (B := Q₁) w₁ z₁

/-- The exchange of the last two blocks of the permuted target of the
first adjacent integral. -/
def firstPastPairSecondPermutation : Equiv.Perm (Fin (BlockShape.length Q₁')) :=
  @Equiv.swap (Fin 3) _ 1 2

local notation "v" => firstPastPairSecondPermutation (a := a) (b := b) (c := c)

private theorem firstPastPairShape_heq : HEq Q₁' Q₂ := by
  apply shape_heq_of_rankCast (firstPastPairRank a b c)
  refine BlockShape.ext_of_size rfl ?_
  intro i
  fin_cases i <;> rfl

set_option maxHeartbeats 1000000 in
private theorem firstPastPairBlocks_heq : HEq δ₁' δ₂ := by
  apply blocks_heq_of_rankCast T (firstPastPairRank a b c) firstPastPairShape_heq rfl
  intro i
  fin_cases i <;> rfl

private theorem firstPastPairParameters_heq : HEq z₁' z₂ := by
  apply heq_of_eq
  funext i
  fin_cases i <;> rfl

private theorem firstPastPairPermutation_heq : HEq v w₂ := by
  apply heq_of_eq
  exact (blockDiagonalPermutation_lastPair b.succ a.succ c.succ
    (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c)).symm

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 3000 in
/-- The last adjacent integral on \(B,A,C\) can be used on the raw
permuted target of the first adjacent integral on \(A,B,C\). -/
theorem firstPastPair_lastIntegral_transport
    [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    (A : InducedMap T Q₂ δ₂ z₂ (permutedBlocks (B := Q₂) w₂ δ₂)
      (permutedParameter (B := Q₂) w₂ z₂))
    (hA : IsIntertwiningIntegral («T» := T) (B := Q₂) μ w₂ δ₂ z₂ A) :
    ∃ A' : InducedMap T Q₁' δ₁' z₁' (permutedBlocks (B := Q₁') v δ₁')
        (permutedParameter (B := Q₁') v z₁'),
      IsIntertwiningIntegral («T» := T) (B := Q₁') μ v δ₁' z₁' A' ∧
      ∀ (f : induced T Q₂ δ₂ z₂) (f' : induced T Q₁' δ₁' z₁'),
        HEq f f' → HEq (A f) (A' f') := by
  have hshape := (firstPastPairShape_heq (a := a) (b := b) (c := c)).symm
  have hblocks := (firstPastPairBlocks_heq F σ₁ σ₂ σ₃).symm
  have hparam := (firstPastPairParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃).symm
  have hperm := (firstPastPairPermutation_heq (a := a) (b := b) (c := c)).symm
  with_reducible_and_instances
    exact exists_intertwiningIntegral_of_rankShape_heq.{uF, max uF uV} T μ
      (firstPastPairRank a b c).symm (B := Q₂) (B' := Q₁') hshape (π := δ₂) (π' := δ₁') hblocks
      (s := z₂) (s' := z₁') hparam (w := w₂) (w' := v) hperm A hA

end Langlands.Shahidi
