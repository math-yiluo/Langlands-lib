import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.LeviJacquetInducedStagesRank
import Langlands.Representation.Shahidi.LeviJacquetFlatLastSwapTarget

/-!
# Induced map for the last adjacent swap
-/

open private lastPairSwapOuter_heq lastPairSwapRefinement_heq
  lastPairSwapBlocks_heq lastPairSwapParameters_heq
  from Langlands.Representation.Shahidi.LeviJacquetFlatLastSwapTarget
open private twistFactor from Langlands.Representation.Shahidi.LeviJacquetFlatLastSwap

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
local notation "D" => twoBlockShape a (b + 1 + c)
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
local notation "P" => lastPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c)
  σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q" => lastPairStagesFactors.{uF, uV} F T (a := a) (b := c) (c := b)
  σ₁ σ₃ σ₂ s₁ s₃ s₂

private theorem lastPairSwapBlockRank (b c : ℕ) : b + 1 + c = c + 1 + b := by omega

local notation "hm" => (rfl : a = a)
local notation "hn" => lastPairSwapBlockRank b c
local notation "e" => reindex (R := F.Carrier) (finCongr (congrArg (· + 1) hm))
local notation "e'" => reindex (R := F.Carrier) (finCongr (congrArg (· + 1) hn))

local notation "πa" => SmoothRep.representation (twistFactor F T (d := a + 1) σ₁ s₁)
local notation "πb" => SmoothRep.representation (twistFactor F T (d := b + 1) σ₂ s₂)
local notation "πc" => SmoothRep.representation (twistFactor F T (d := c + 1) σ₃ s₃)
local notation "πBC" => PadicField.TopologicalData.normalizedProductInduced T
  (twoBlockShape b c) (pairFamily πb πc)
local notation "πCB" => PadicField.TopologicalData.normalizedProductInduced T
  (twoBlockShape c b) (pairFamily πc πb)
set_option hygiene false in
set_option quotPrecheck false in
local notation "ρA" => (πa).comp (MulEquiv.toMonoidHom e)
set_option hygiene false in
set_option quotPrecheck false in
local notation "ρCB" => (πCB).comp (MulEquiv.toMonoidHom e')

set_option maxHeartbeats 1000000 in
/-- Identify the singleton and the swapped pair with their ordered factor
representations pulled back to the original ranks. -/
def lastPairStagesTargetFactors :=
  let q := Q
  coarseStagesPairFactorsRank.{uF, max uF uV, max uF uV} F hm hn
    (σ₁ := πa) (σ₂ := πCB) (R := R_w) (R' := S')
    («δ» := δ_w) («δ'» := δ') («z» := z_w) («z'» := z')
    (lastPairSwapOuter_heq (a := a) (b := b) (c := c))
    (lastPairSwapRefinement_heq (a := a) (b := b) (c := c))
    (lastPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃)
    (lastPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃) q

set_option maxHeartbeats 1000000 in
/-- The two factor maps of the last adjacent operator in the ordered
products \(A(BC)\) and \(A(CB)\). -/
def lastPairStagesInducingMaps
    (A : ∀ i, (Y i).representation.IntertwiningMap (Y_w i).representation) :=
  let source := P
  let target := lastPairStagesTargetFactors.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
  inducingMapsUnderFactorEquiv (π := Y) (π' := Y_w)
    (ρ := pairFamily πa πBC) (ρ' := pairFamily ρA ρCB) T D A source target

set_option hygiene false in
set_option quotPrecheck false in
local notation "lastPairComparison[" A ", " f "]" =>
  let source := P
  let target := Q
  coarseStagesSourceRankCast_inducedBlockMap.{uF, max uF uV, max uF uV} F hm hn
    (π₁ := πa) (π₂ := πBC) (σ₁ := πa) (σ₂ := πCB) (P₀ := Y)
    (R := R_w) (R' := S') («δ» := δ_w) («δ'» := δ') («z» := z_w) («z'» := z')
    (lastPairSwapOuter_heq (a := a) (b := b) (c := c))
    (lastPairSwapRefinement_heq (a := a) (b := b) (c := c))
    (lastPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃)
    (lastPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃) source target A f

set_option maxHeartbeats 1500000 in
/-- After changing the coarse stage realizations, the blockwise operator
is induced from the two transported factor maps. -/
theorem lastPairStagesRankCast_inducedBlockMap
    (A : ∀ i, (Y i).representation.IntertwiningMap (Y_w i).representation)
    (f : induced T D Y 0) : type_of% lastPairComparison[A, f] :=
  lastPairComparison[A, f]

end Langlands.Shahidi
