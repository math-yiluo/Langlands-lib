import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.LeviJacquetFirstSwapInducedMap
import Langlands.Representation.NormalizedIntertwining.IdentityPresentation

/-!
# Singleton factor for the first adjacent swap
-/

open private firstPairSwapOuter_heq firstPairSwapRefinement_heq
  firstPairSwapBlocks_heq firstPairSwapParameters_heq
  from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTarget
open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric MeasureTheory NormalizedIntertwining Parabolic Whittaker

universe uF uV

private theorem intertwiningIntegral_apply_heq_of_eq_one
    {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
    [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    {N : ℕ} {B : BlockShape N} {w : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ}
    {A : InducedMap T B π s (permutedBlocks w π) (permutedParameter w s)}
    (hw : w = 1) (hA : IsIntertwiningIntegral μ w π s A) (f : induced T B π s) :
    HEq (A f) f := by
  subst w
  exact heq_of_eq (intertwiningIntegral_one_apply hA f)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "T" => F.canonicalTopologicalData
local notation "D" => twoBlockShape (a + 1 + b) c
local notation "S" => rightRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "S'" => rightRefinement (Nat.succ b) (Nat.succ a) (Nat.succ c)
  (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c)
local notation "w" => firstPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "R_w" => blockDiagonalRefinement D S w

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => firstPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ'" => firstPairStagesBlocks.{uF, uV} F T (a := b) (b := a) (c := c) σ₂ σ₁ σ₃
local notation "δ_w" => (fun i => permutedBlocks (w i) (δ i))
local notation "z" => firstPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "z'" => firstPairStagesParameters (a := b) (b := a) (c := c) s₂ s₁ s₃
local notation "z_w" => (fun i => permutedParameter (w i) (z i))

set_option hygiene false in
set_option quotPrecheck false in
local notation "Y" => innerBlocks.{uF, max uF uV} T D S δ z
set_option hygiene false in
set_option quotPrecheck false in
local notation "Y_w" => innerBlocks.{uF, max uF uV} T D R_w δ_w z_w
set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => firstPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c)
  σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q" => firstPairStagesFactors.{uF, uV} F T (a := b) (b := a) (c := c)
  σ₂ σ₁ σ₃ s₂ s₁ s₃

private theorem firstPairSwapBlockRank (a b : ℕ) : a + 1 + b = b + 1 + a := by omega

local notation "hm" => firstPairSwapBlockRank a b
local notation "hn" => (rfl : c = c)
local notation "πc" => SmoothRep.representation (factorTwist F T (d := c + 1) σ₃ s₃)
local notation "πBA" => PadicField.TopologicalData.normalizedProductInduced T
  (twoBlockShape b a)
  (pairFamily (SmoothRep.representation (factorTwist F T (d := b + 1) σ₂ s₂))
    (SmoothRep.representation (factorTwist F T (d := a + 1) σ₁ s₁)))

set_option maxHeartbeats 1200000 in
private theorem firstPairSingletonFactors_apply
    (f : induced T (S 1) (δ 1) (z 1)) : Q 1 f = P 1 f := by
  rfl

set_option maxHeartbeats 2200000 in
private theorem firstPairSingletonTarget_apply
    (f : induced T (S 1) (δ 1) (z 1)) :
    firstPairStagesTargetFactors.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ 1 f = Q 1 f := by
  let fw : (Y_w 1).obj := f
  let f' : induced T (S' 1) (δ' 1) (z' 1) := f
  have hf : HEq fw f' := by rfl
  have h := coarseStagesPairFactorsRank_apply.{uF, max uF uV, max uF uV} F hm hn
    (σ₁ := πBA) (σ₂ := πc) (R := R_w) (R' := S')
    («δ» := δ_w) («δ'» := δ') («z» := z_w) («z'» := z')
    (firstPairSwapOuter_heq (a := a) (b := b) (c := c))
    (firstPairSwapRefinement_heq (a := a) (b := b) (c := c))
    (firstPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃)
    (firstPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃) Q 1 fw f' hf
  exact h

set_option maxHeartbeats 1300000 in
private theorem firstPairSingletonTransport_apply
    (A : ∀ i, (Y i).representation.IntertwiningMap (Y_w i).representation)
    (hA : ∀ f : induced T (S 1) (δ 1) (z 1), A 1 f = f)
    (x : (σ₃ : Type (max uF uV))) :
    firstPairStagesInducingMaps.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ A 1 x = x := by
  let E := P 1
  let f : induced T (S 1) (δ 1) (z 1) := E.symm x
  let R := firstPairStagesTargetFactors.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
  have hR : R 1 (A 1 f) = R 1 f := congrArg (fun y => R 1 y) (hA f)
  have hTarget := firstPairSingletonTarget_apply.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f
  have hFactors := firstPairSingletonFactors_apply.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f
  have hSource : P 1 f = x := E.toLinearEquiv.apply_symm_apply x
  exact hR.trans (hTarget.trans (hFactors.trans hSource))

/-- The inner section maps from the refinement of \((AB)C\) to its
block-diagonally permuted refinement. -/
abbrev FirstPairStagesMaps :=
  ∀ i, InducedMap T (S i) (δ i) (z i) (δ_w i) (z_w i)

set_option maxHeartbeats 1400000 in
/-- The factor map on the singleton in the first adjacent swap is the
identity when its inner operator is the intertwining integral. -/
theorem firstPairStagesInducingMaps_singleton_apply
    [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (A : ∀ i, InducedMap T (S i) (δ i) (z i) (δ_w i) (z_w i))
    (hA : ∀ i, IsIntertwiningIntegral μ (w i) (δ i) (z i) (A i))
    (x : (σ₃ : Type (max uF uV))) :
    firstPairStagesInducingMaps.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ A 1 x = x := by
  refine firstPairSingletonTransport_apply.{uF, uV} F (a := a) (b := b) (c := c)
    σ₁ σ₂ σ₃ s₁ s₂ s₃ A ?_ x
  intro f
  have hw : w 1 = (1 : Equiv.Perm (Fin ((S 1).length))) := rfl
  have h := @intertwiningIntegral_apply_heq_of_eq_one.{uF, max uF uV} p _ F T _ μ
    ((D).size (1 : Fin 2)) (S 1) (w 1) (δ 1) (z 1) (A 1) hw (hA 1) f
  exact eq_of_heq h

end Langlands.Shahidi
