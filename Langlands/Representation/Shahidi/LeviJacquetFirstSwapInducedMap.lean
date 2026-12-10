import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.LeviJacquetInducedStagesRank

/-!
# Induced map for the first adjacent swap
-/

open private firstPairSwapOuter_heq firstPairSwapRefinement_heq
  firstPairSwapBlocks_heq firstPairSwapParameters_heq
  from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTarget
open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric NormalizedIntertwining Parabolic Whittaker

universe uF uV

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
local notation "e" => reindex (R := F.Carrier) (finCongr (congrArg (· + 1) hm))
local notation "e'" => reindex (R := F.Carrier) (finCongr (congrArg (· + 1) hn))

local notation "πa" => SmoothRep.representation (factorTwist F T (d := a + 1) σ₁ s₁)
local notation "πb" => SmoothRep.representation (factorTwist F T (d := b + 1) σ₂ s₂)
local notation "πc" => SmoothRep.representation (factorTwist F T (d := c + 1) σ₃ s₃)
local notation "πAB" => PadicField.TopologicalData.normalizedProductInduced T
  (twoBlockShape a b) (pairFamily πa πb)
local notation "πBA" => PadicField.TopologicalData.normalizedProductInduced T
  (twoBlockShape b a) (pairFamily πb πa)
set_option hygiene false in
set_option quotPrecheck false in
local notation "ρBA" => (πBA).comp (MulEquiv.toMonoidHom e)
set_option hygiene false in
set_option quotPrecheck false in
local notation "ρC" => (πc).comp (MulEquiv.toMonoidHom e')

set_option maxHeartbeats 1000000 in
/-- Identify the swapped pair and the singleton with their ordered factor
representations pulled back to the original ranks. -/
def firstPairStagesTargetFactors :=
  let q := Q
  coarseStagesPairFactorsRank.{uF, max uF uV, max uF uV} F hm hn
    (σ₁ := πBA) (σ₂ := πc) (R := R_w) (R' := S')
    («δ» := δ_w) («δ'» := δ') («z» := z_w) («z'» := z')
    (firstPairSwapOuter_heq (a := a) (b := b) (c := c))
    (firstPairSwapRefinement_heq (a := a) (b := b) (c := c))
    (firstPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃)
    (firstPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃) q

set_option maxHeartbeats 1000000 in
/-- The two factor maps of the first adjacent operator in the ordered
products \((AB)C\) and \((BA)C\). -/
def firstPairStagesInducingMaps
    (A : ∀ i, (Y i).representation.IntertwiningMap (Y_w i).representation) :=
  let source := P
  let target := firstPairStagesTargetFactors.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
  inducingMapsUnderFactorEquiv (π := Y) (π' := Y_w)
    (ρ := pairFamily πAB πc) (ρ' := pairFamily ρBA ρC) T D A source target

set_option hygiene false in
set_option quotPrecheck false in
local notation "firstPairComparison[" A ", " f "]" =>
  let source := P
  let target := Q
  coarseStagesSourceRankCast_inducedBlockMap.{uF, max uF uV, max uF uV} F hm hn
    (π₁ := πAB) (π₂ := πc) (σ₁ := πBA) (σ₂ := πc) (P₀ := Y)
    (R := R_w) (R' := S') («δ» := δ_w) («δ'» := δ') («z» := z_w) («z'» := z')
    (firstPairSwapOuter_heq (a := a) (b := b) (c := c))
    (firstPairSwapRefinement_heq (a := a) (b := b) (c := c))
    (firstPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃)
    (firstPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃) source target A f

set_option maxHeartbeats 1500000 in
/-- After changing the coarse stage realizations, the blockwise operator
is induced from the two transported factor maps. -/
theorem firstPairStagesRankCast_inducedBlockMap
    (A : ∀ i, (Y i).representation.IntertwiningMap (Y_w i).representation)
    (f : induced T D Y 0) : type_of% firstPairComparison[A, f] :=
  firstPairComparison[A, f]

end Langlands.Shahidi
