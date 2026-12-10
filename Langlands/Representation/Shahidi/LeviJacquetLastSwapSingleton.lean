import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.LeviJacquetLastSwapInducedMap
import Langlands.Representation.NormalizedIntertwining.IdentityPresentation

/-!
# Singleton factor for the last adjacent swap
-/

open private lastPairSwapOuter_heq lastPairSwapRefinement_heq
  lastPairSwapBlocks_heq lastPairSwapParameters_heq
  from Langlands.Representation.Shahidi.LeviJacquetFlatLastSwapTarget
open private twistFactor from Langlands.Representation.Shahidi.LeviJacquetFlatLastSwap

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric MeasureTheory NormalizedIntertwining Parabolic Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "T" => F.canonicalTopologicalData
local notation "D" => twoBlockShape a (b + 1 + c)
local notation "D'" => twoBlockShape a (c + 1 + b)
local notation "S" => leftRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "S'" => leftRefinement (Nat.succ a) (Nat.succ c) (Nat.succ b)
  (Nat.succ_pos a) (Nat.succ_pos c) (Nat.succ_pos b)
local notation "w" => lastPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "R_w" => blockDiagonalRefinement D S w

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ'" => lastPairStagesBlocks.{uF, uV} F T (a := a) (b := c) (c := b) σ₁ σ₃ σ₂
local notation "δ_w" => (fun i => permutedBlocks (w i) (δ i))
local notation "z" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "z'" => lastPairStagesParameters (a := a) (b := c) (c := b) s₁ s₃ s₂
local notation "z_w" => (fun i => permutedParameter (w i) (z i))

set_option hygiene false in
set_option quotPrecheck false in
local notation "Y" => innerBlocks.{uF, max uF uV} T D S δ z
set_option hygiene false in
set_option quotPrecheck false in
local notation "Y_w" => innerBlocks.{uF, max uF uV} T D R_w δ_w z_w
set_option hygiene false in
set_option quotPrecheck false in
local notation "Y'" => innerBlocks.{uF, max uF uV} T D' S' δ' z'
set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => lastPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c)
  σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q" => lastPairStagesFactors.{uF, uV} F T (a := a) (b := c) (c := b)
  σ₁ σ₃ σ₂ s₁ s₃ s₂

private theorem lastPairSwapBlockRank (b c : ℕ) : b + 1 + c = c + 1 + b := by omega

local notation "hm" => (rfl : a = a)
local notation "hn" => lastPairSwapBlockRank b c

local notation "πa" => SmoothRep.representation (twistFactor F T (d := a + 1) σ₁ s₁)
local notation "πb" => SmoothRep.representation (twistFactor F T (d := b + 1) σ₂ s₂)
local notation "πc" => SmoothRep.representation (twistFactor F T (d := c + 1) σ₃ s₃)
local notation "πCB" => PadicField.TopologicalData.normalizedProductInduced T
  (twoBlockShape c b) (pairFamily πc πb)

set_option maxHeartbeats 1200000 in
private theorem lastPairSingletonFactors_apply
    (f : induced T (S 0) (δ 0) (z 0)) : Q 0 f = P 0 f := by
  rfl

set_option maxHeartbeats 1400000 in
/-- The pulled-back and ordered target factor equivalences agree on
corresponding inner sections for the last adjacent swap. -/
theorem lastPairStagesTargetFactors_apply
    (i : Fin 2) (x : (Y_w i).obj) (y : (Y' i).obj) (hxy : HEq x y) :
    lastPairStagesTargetFactors.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ i x =
      Q i y := by
  have h := coarseStagesPairFactorsRank_apply.{uF, max uF uV, max uF uV} F hm hn
    (σ₁ := πa) (σ₂ := πCB) (R := R_w) (R' := S')
    («δ» := δ_w) («δ'» := δ') («z» := z_w) («z'» := z')
    (lastPairSwapOuter_heq (a := a) (b := b) (c := c))
    (lastPairSwapRefinement_heq (a := a) (b := b) (c := c))
    (lastPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃)
    (lastPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃) Q i x y hxy
  exact h

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
private theorem lastPairSingletonTarget_apply
    (f : (Y' 0).obj) :
    let fw : (Y_w 0).obj := f
    lastPairStagesTargetFactors.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ 0 fw =
      Q 0 f := by
  intro fw
  have hf : HEq fw f := @HEq.refl (Y' 0).obj f
  have h := lastPairStagesTargetFactors_apply.{uF, uV} F (a := a) (b := b) (c := c)
    σ₁ σ₂ σ₃ s₁ s₂ s₃ 0 fw f hf
  exact h

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1700000 in
private theorem lastPairSingletonTransport_apply
    (A : ∀ i, (Y i).representation.IntertwiningMap (Y_w i).representation)
    (hA : ∀ f : induced T (S 0) (δ 0) (z 0), A 0 f = f)
    (x : (σ₁ : Type (max uF uV))) :
    lastPairStagesInducingMaps.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ A 0 x = x := by
  let E := P 0
  let f : induced T (S 0) (δ 0) (z 0) := E.symm x
  let fw : (Y_w 0).obj := f
  let f' : (Y' 0).obj := f
  let R := lastPairStagesTargetFactors.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
  have hR : R 0 (A 0 f) = R 0 fw := congrArg (fun y : (Y_w 0).obj => R 0 y) (hA f)
  have hTarget : R 0 fw = Q 0 f' :=
    lastPairSingletonTarget_apply.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ f'
  have hFactors : Q 0 f' = E f :=
    lastPairSingletonFactors_apply.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ f
  have hSource : E f = x := E.toLinearEquiv.apply_symm_apply x
  exact hR.trans (hTarget.trans (hFactors.trans hSource))

/-- The inner section maps from the refinement of \(A(BC)\) to its
block-diagonally permuted refinement. -/
abbrev LastPairStagesMaps :=
  ∀ i, InducedMap T (S i) (δ i) (z i) (δ_w i) (z_w i)

set_option maxHeartbeats 1400000 in
/-- The factor map on the singleton in the last adjacent swap is the
identity when its inner operator is the intertwining integral. -/
theorem lastPairStagesInducingMaps_singleton_apply
    [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (A : ∀ i, InducedMap T (S i) (δ i) (z i) (δ_w i) (z_w i))
    (hA : ∀ i, IsIntertwiningIntegral μ (w i) (δ i) (z i) (A i))
    (x : (σ₁ : Type (max uF uV))) :
    lastPairStagesInducingMaps.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ A 0 x = x := by
  refine lastPairSingletonTransport_apply.{uF, uV} F (a := a) (b := b) (c := c)
    σ₁ σ₂ σ₃ s₁ s₂ s₃ A ?_ x
  intro f
  exact @intertwiningIntegral_one_apply.{uF, max uF uV} p _ F T
    ((D).size (0 : Fin 2)) (S 0) _ μ (δ 0) (z 0) (A 0) (hA 0) f

end Langlands.Shahidi
