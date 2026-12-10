import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.LeviJacquetFirstSwapSingleton
import Langlands.Representation.Shahidi.LeviJacquetLastSwapSingleton
import Langlands.Representation.Shahidi.LeviJacquetPairCoefficient
import Langlands.Representation.Shahidi.LeviJacquetPairStageTransport

/-! # The pair integral in the factor maps of an adjacent swap -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Geometric MeasureTheory NormalizedIntertwining Parabolic Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

private structure SwapSlot (T' : F.TopologicalData) (N : ℕ) where
  shape : BlockShape N
  family : Blocks.{uF, uV} T' shape
  perm : Equiv.Perm (Fin shape.length)
  parameter : Fin shape.length → ℂ

section Slot

variable {T' : F.TopologicalData} {N : ℕ}

private abbrev SwapSlot.Map (A : SwapSlot.{uF, uV} T' N) :=
  InducedMap T' A.shape (B' := permutedShape A.shape A.perm) A.family A.parameter
    (permutedBlocks A.perm A.family) (permutedParameter A.perm A.parameter)

private abbrev SwapSlot.IsIntegral [MeasurableSpace F.Carrier]
    (A : SwapSlot.{uF, uV} T' N) (μ : Measure F.Carrier) (M : A.Map) : Prop :=
  IsIntertwiningIntegral (T := T') (B := A.shape) μ A.perm A.family A.parameter M

variable {A B : SwapSlot.{uF, uV} T' N}

private theorem swapSlot_cast_apply_heq (h : A = B) (M : A.Map)
    (f : induced T' A.shape A.family A.parameter)
    (g : induced T' B.shape B.family B.parameter) (hfg : HEq f g) :
    HEq ((cast (congrArg SwapSlot.Map h) M) g) (M f) := by
  subst B
  obtain rfl := eq_of_heq hfg
  rfl

private theorem swapSlot_cast_isIntertwiningIntegral
    [MeasurableSpace F.Carrier] (h : A = B) (μ : Measure F.Carrier) (M : A.Map)
    (hM : A.IsIntegral μ M) :
    B.IsIntegral μ (cast (congrArg SwapSlot.Map h) M) := by
  subst B
  exact hM

end Slot

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)

private theorem exchangedParameter_pair (x y : ℂ) :
    exchangedParameter ![x, y] = ![y, x] := by
  funext i
  fin_cases i <;> rfl

section Exchanged

variable {m n : ℕ}
  (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "AB" => twoBlockShape m n
local notation "BA" => twoBlockShape n m
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) A B
local notation "πBA" => Classification.twoBlockFactors (Nat.succ_pos n) (Nat.succ_pos m) B A

set_option maxHeartbeats 850000 in
private theorem exists_exchangedStagePairSections (s t : Fin 2 → ℂ)
    (ht : exchangedParameter s = t)
    (g : induced T (permutedShape AB τ) (permutedBlocks τ πAB) (permutedParameter (B := AB) τ s)) :
    ∃ (f : induced T BA (pairSmoothFamily T B A) t) (y : induced T BA πBA t),
      HEq f y ∧ HEq f g ∧
      HEq (twistedPairSourceEquiv B A t y) (twistedPairTargetSection A B s g) := by
  subst t
  let y := exchangedVector A B s g
  let h := (pairSmoothFamily_eq_twoBlockFactors B A).symm
  let f := inducedFamilyEqEquiv BA h (exchangedParameter s) y
  have hfy := inducedFamilyEqEquiv_apply_heq BA h (exchangedParameter s) y
  exact ⟨f, y, hfy, hfy.trans (exchangedVector_heq A B s g), HEq.rfl⟩

end Exchanged

open private firstPairSwapOuter_heq firstPairSwapRefinement_heq
  firstPairSwapBlocks_heq firstPairSwapParameters_heq
  from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTarget
open private firstPairSwapBlockRank from Langlands.Representation.Shahidi.LeviJacquetFirstSwapInducedMap
open private twistFactor from Langlands.Representation.Shahidi.LeviJacquetPairStageTransport

section FirstPair

variable {a b c : ℕ}
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "D" => twoBlockShape (a + 1 + b) c
local notation "D'" => twoBlockShape (b + 1 + a) c
local notation "S" => rightRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "S'" => rightRefinement (Nat.succ b) (Nat.succ a) (Nat.succ c)
  (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c)
local notation "w" => firstPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "S_w" => blockDiagonalRefinement D S w

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => firstPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ'" => firstPairStagesBlocks.{uF, uV} F T σ₂ σ₁ σ₃
local notation "δ_w" => (fun i => permutedBlocks (w i) (δ i))
local notation "z" => firstPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "z'" => firstPairStagesParameters (a := b) (b := a) (c := c) s₂ s₁ s₃
local notation "z_w" => (fun i => permutedParameter (w i) (z i))
set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => firstPairStagesFactors.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q" => firstPairStagesFactors.{uF, uV} F T σ₂ σ₁ σ₃ s₂ s₁ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q_w" => firstPairStagesTargetFactors.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "Maps" => FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃

local notation "AB" => twoBlockShape a b
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos a) (Nat.succ_pos b) σ₁ σ₂
local notation "zAB" => (![s₁, s₂] : Fin 2 → ℂ)
local notation "π₃" => SmoothRep.representation (twistFactor σ₃ s₃)
local notation "ρBA" => twoBlockInduced F b a (SmoothRep.representation (twistFactor σ₂ s₂))
  (SmoothRep.representation (twistFactor σ₁ s₁))
local notation "δAB" => pairSmoothFamily T σ₁ σ₂
set_option hygiene false in
set_option quotPrecheck false in
local notation "StageSlot[" i "]" => (⟨S i, δ i, w i, z i⟩ : SwapSlot.{uF, max uF uV} T ((D).size i))

private abbrev firstPairLiteralSlot : SwapSlot.{uF, max uF uV} T ((D).size 0) :=
  ⟨AB, πAB, τ, zAB⟩

set_option hygiene false in
set_option quotPrecheck false in
local notation "AB_slot" => firstPairLiteralSlot.{uF, uV} (c := c) σ₁ σ₂ s₁ s₂

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem firstPairStagesTargetFactors_apply
    (i : Fin 2) (x : (innerBlocks T D S_w δ_w z_w i).obj)
    (y : (innerBlocks T D' S' δ' z' i).obj) (hxy : HEq x y) :
    Q_w i x = Q i y := by
  exact coarseStagesPairFactorsRank_apply.{uF, max uF uV, max uF uV}
    F (firstPairSwapBlockRank a b) (rfl : c = c)
    (σ₁ := ρBA) (σ₂ := π₃) (R := S_w) (R' := S')
    («δ» := δ_w) («δ'» := δ') («z» := z_w) («z'» := z')
    (firstPairSwapOuter_heq (a := a) (b := b) (c := c))
    (firstPairSwapRefinement_heq (a := a) (b := b) (c := c))
    (firstPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃)
    (firstPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃) Q i x y hxy

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem firstPairStagesSlot_eq : StageSlot[0] = AB_slot :=
  (show StageSlot[0] = ⟨AB, δAB, τ, zAB⟩ from rfl).trans
    (congrArg (fun π => (⟨AB, π, τ, zAB⟩ : SwapSlot.{uF, max uF uV} T ((D).size 0)))
      (pairSmoothFamily_eq_twoBlockFactors σ₁ σ₂))

private def firstPairStagesSlotMap (M : Maps) (i : Fin 2) : (StageSlot[i]).Map :=
  show InducedMap T (S i) (δ i) (z i) (δ_w i) (z_w i) from M i

private theorem firstPairStagesSlotMap_isIntegral
    [MeasurableSpace F.Carrier] (μ : Measure F.Carrier) (M : Maps)
    (hM : ∀ i, IsIntertwiningIntegral («T» := T) (B := S i) μ (w i) (δ i) (z i) (M i))
    (i : Fin 2) :
    (StageSlot[i]).IsIntegral μ
      (firstPairStagesSlotMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M i) :=
  hM i

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The first adjacent swap on the pair of classification factors. -/
def firstPairStagesLiteralMap (M : Maps) : (AB_slot).Map :=
  @cast (StageSlot[0]).Map (AB_slot).Map
    (congrArg SwapSlot.Map (firstPairStagesSlot_eq.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃))
    (firstPairStagesSlotMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M 0)

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- If the staged operators compute their integrals, the transported pair
operator computes the two-block transposition integral. -/
theorem firstPairStagesLiteralMap_isIntertwiningIntegral
    [MeasurableSpace F.Carrier] (μ : Measure F.Carrier) (M : Maps)
    (hM : ∀ i, IsIntertwiningIntegral («T» := T) (B := S i) μ (w i) (δ i) (z i) (M i)) :
    (AB_slot).IsIntegral μ
      (firstPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M) := by
  unfold firstPairStagesLiteralMap
  with_reducible_and_instances
    exact swapSlot_cast_isIntertwiningIntegral (A := StageSlot[0]) (B := AB_slot)
      (firstPairStagesSlot_eq.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃) μ
      (firstPairStagesSlotMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M 0)
      (firstPairStagesSlotMap_isIntegral.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ μ M hM 0)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem firstPairStagesInducingMaps_apply
    (M : Maps) (i : Fin 2) (f : induced T (S i) (δ i) (z i)) :
    firstPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ M i (P i f) =
      Q_w i (M i f) := by
  change Q_w i (M i ((P i).symm (P i f))) = Q_w i (M i f)
  exact congrArg (fun x : induced T (S i) (δ i) (z i) => Q_w i (M i x))
    ((P i).left_inv f)

private theorem firstPairStagesSlotMap_apply
    (M : Maps) (i : Fin 2) (f : induced T (S i) (δ i) (z i)) :
    firstPairStagesSlotMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M i f = M i f :=
  rfl

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem firstPairStagesLiteralMap_apply_heq
    (M : Maps) (f : induced T (S 0) (δ 0) (z 0)) (g : induced T AB πAB zAB) (hfg : HEq f g) :
    HEq (firstPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M g) (M 0 f) := by
  unfold firstPairStagesLiteralMap
  have hv := swapSlot_cast_apply_heq (A := StageSlot[0]) (B := AB_slot)
    (firstPairStagesSlot_eq.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃)
    (firstPairStagesSlotMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M 0) f g hfg
  have hmap := firstPairStagesSlotMap_apply.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M 0 f
  with_reducible_and_instances exact hv.trans (heq_of_eq hmap)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem firstPairStagesTargetFactors_pair_apply
    (x : (innerBlocks T D S_w δ_w z_w 0).obj)
    (v : induced T (permutedShape AB τ) (permutedBlocks τ πAB) (permutedParameter (B := AB) τ zAB))
    (hxv : HEq x v) :
    HEq (Q_w 0 x) (twistedPairTargetSection σ₁ σ₂ zAB v) := by
  obtain ⟨f', v', hf', hfv, hv'⟩ := exists_exchangedStagePairSections σ₁ σ₂
    zAB ![s₂, s₁] (exchangedParameter_pair s₁ s₂) v
  have htarget := firstPairStagesTargetFactors_apply.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃
    0 x f' (hxv.trans hfv.symm)
  have hpair := firstPairStagesFactors_pair_apply.{uF, uV} σ₂ σ₁ σ₃ s₂ s₁ s₃ f' v' hf'
  exact (heq_of_eq htarget).trans (hpair.trans hv')

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The factor map on the first adjacent pair agrees with the literal
two-block intertwiner after transport of its source and target sections. -/
theorem firstPairStagesInducingMaps_pair_apply
    (M : Maps) (f : induced T (S 0) (δ 0) (z 0)) (g : induced T AB πAB zAB) (hfg : HEq f g) :
    HEq (firstPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ M 0 (P 0 f))
      (twistedPairTargetSection σ₁ σ₂ zAB
        (firstPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M g)) := by
  let v := firstPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M g
  have hv := firstPairStagesLiteralMap_apply_heq.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M f g hfg
  have htarget := firstPairStagesTargetFactors_pair_apply.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃
    (M 0 f) v hv.symm
  have hsource := firstPairStagesInducingMaps_apply.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M 0 f
  exact (heq_of_eq hsource).trans htarget

end FirstPair

section LastPair

variable {a b c : ℕ}
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w" => lastPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "S_w" => blockDiagonalRefinement D S w

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "δ_w" => (fun i => permutedBlocks (w i) (δ i))
local notation "z" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "z_w" => (fun i => permutedParameter (w i) (z i))
set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => lastPairStagesFactors.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q_w" => lastPairStagesTargetFactors.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "Maps" => LastPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃

local notation "BC" => twoBlockShape b c
local notation "πBC" => Classification.twoBlockFactors (Nat.succ_pos b) (Nat.succ_pos c) σ₂ σ₃
local notation "zBC" => (![s₂, s₃] : Fin 2 → ℂ)
local notation "δBC" => pairSmoothFamily T σ₂ σ₃

set_option hygiene false in
set_option quotPrecheck false in
local notation "StageSlot[" i "]" => (⟨S i, δ i, w i, z i⟩ : SwapSlot.{uF, max uF uV} T ((D).size i))

private abbrev lastPairLiteralSlot : SwapSlot.{uF, max uF uV} T ((D).size 1) :=
  ⟨BC, πBC, τ, zBC⟩

set_option hygiene false in
set_option quotPrecheck false in
local notation "BC_slot" => lastPairLiteralSlot.{uF, uV} (a := a) σ₂ σ₃ s₂ s₃

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem lastPairStagesSlot_eq : StageSlot[1] = BC_slot :=
  (show StageSlot[1] = ⟨BC, δBC, τ, zBC⟩ from rfl).trans
    (congrArg (fun π => (⟨BC, π, τ, zBC⟩ : SwapSlot.{uF, max uF uV} T ((D).size 1)))
      (pairSmoothFamily_eq_twoBlockFactors σ₂ σ₃))

private def lastPairStagesSlotMap (M : Maps) (i : Fin 2) : (StageSlot[i]).Map :=
  show InducedMap T (S i) (δ i) (z i) (δ_w i) (z_w i) from M i

private theorem lastPairStagesSlotMap_isIntegral
    [MeasurableSpace F.Carrier] (μ : Measure F.Carrier) (M : Maps)
    (hM : ∀ i, IsIntertwiningIntegral («T» := T) (B := S i) μ (w i) (δ i) (z i) (M i))
    (i : Fin 2) :
    (StageSlot[i]).IsIntegral μ
      (lastPairStagesSlotMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M i) :=
  hM i

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The last adjacent swap on the pair of classification factors. -/
def lastPairStagesLiteralMap (M : Maps) : (BC_slot).Map := by
  let M₁ := lastPairStagesSlotMap.{uF, uV} (F := F) σ₁ σ₂ σ₃ s₁ s₂ s₃ M 1
  with_reducible_and_instances
    exact @cast (StageSlot[1]).Map (BC_slot).Map
      (congrArg SwapSlot.Map (lastPairStagesSlot_eq.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃)) M₁

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- If the staged operators compute their integrals, the transported pair
operator computes the two-block transposition integral. -/
theorem lastPairStagesLiteralMap_isIntertwiningIntegral
    [MeasurableSpace F.Carrier] (μ : Measure F.Carrier) (M : Maps)
    (hM : ∀ i, IsIntertwiningIntegral («T» := T) (B := S i) μ (w i) (δ i) (z i) (M i)) :
    (BC_slot).IsIntegral μ
      (lastPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M) := by
  unfold lastPairStagesLiteralMap
  with_reducible_and_instances
    exact swapSlot_cast_isIntertwiningIntegral (A := StageSlot[1]) (B := BC_slot)
      (lastPairStagesSlot_eq.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃) μ
      (lastPairStagesSlotMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M 1)
      (lastPairStagesSlotMap_isIntegral.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ μ M hM 1)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem lastPairStagesInducingMaps_apply
    (M : Maps) (i : Fin 2) (f : induced T (S i) (δ i) (z i)) :
    lastPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ M i (P i f) =
      Q_w i (M i f) := by
  change Q_w i (M i ((P i).symm (P i f))) = Q_w i (M i f)
  exact congrArg (fun x : induced T (S i) (δ i) (z i) => Q_w i (M i x))
    ((P i).left_inv f)

private theorem lastPairStagesSlotMap_apply
    (M : Maps) (i : Fin 2) (f : induced T (S i) (δ i) (z i)) :
    lastPairStagesSlotMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M i f = M i f :=
  rfl

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem lastPairStagesLiteralMap_apply_heq
    (M : Maps) (f : induced T (S 1) (δ 1) (z 1)) (g : induced T BC πBC zBC) (hfg : HEq f g) :
    HEq (lastPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M g) (M 1 f) := by
  unfold lastPairStagesLiteralMap
  have hv := swapSlot_cast_apply_heq (A := StageSlot[1]) (B := BC_slot)
    (lastPairStagesSlot_eq.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃)
    (lastPairStagesSlotMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M 1) f g hfg
  have hmap := lastPairStagesSlotMap_apply.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M 1 f
  with_reducible_and_instances exact hv.trans (heq_of_eq hmap)

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem lastPairStagesTargetFactors_pair_apply
    (x : (innerBlocks T D S_w δ_w z_w 1).obj)
    (v : induced T (permutedShape BC τ) (permutedBlocks τ πBC) (permutedParameter (B := BC) τ zBC))
    (hxv : HEq x v) :
    HEq (Q_w 1 x) (twistedPairTargetSection σ₂ σ₃ zBC v) := by
  obtain ⟨f', v', hf', hfv, hv'⟩ := exists_exchangedStagePairSections σ₂ σ₃
    zBC ![s₃, s₂] (exchangedParameter_pair s₂ s₃) v
  have hxf := hxv.trans hfv.symm
  have htarget := lastPairStagesTargetFactors_apply.{uF, uV} F (a := a) (b := b) (c := c)
    σ₁ σ₂ σ₃ s₁ s₂ s₃ 1 x f' hxf
  have hpair := lastPairStagesFactors_pair_apply.{uF, uV} σ₁ σ₃ σ₂ s₁ s₃ s₂ f' v' hf'
  with_reducible_and_instances exact (heq_of_eq htarget).trans (hpair.trans hv')

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The factor map on the last adjacent pair agrees with the literal
two-block intertwiner after transport of its source and target sections. -/
theorem lastPairStagesInducingMaps_pair_apply
    (M : Maps) (f : induced T (S 1) (δ 1) (z 1)) (g : induced T BC πBC zBC) (hfg : HEq f g) :
    HEq (lastPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ M 1 (P 1 f))
      (twistedPairTargetSection σ₂ σ₃ zBC
        (lastPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M g)) := by
  let v := lastPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M g
  have hv := lastPairStagesLiteralMap_apply_heq.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M f g hfg
  have htarget := lastPairStagesTargetFactors_pair_apply.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃
    (M 1 f) v hv.symm
  have hsource := lastPairStagesInducingMaps_apply.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M 1 f
  exact (heq_of_eq hsource).trans htarget

end LastPair

end Langlands.Shahidi
