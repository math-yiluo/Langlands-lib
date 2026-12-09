import Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport

/-!
# Rank transport of the first adjacent target
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric Parabolic

universe uF uV

section RankTransport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N N' : ℕ} (h : N = N') {D : BlockShape N} {D' : BlockShape N'}
  {R : BlockRefinement D} {R' : BlockRefinement D'}
  {δ : ∀ i, Blocks.{uF, uV} T (R i)} {δ' : ∀ i, Blocks.{uF, uV} T (R' i)}
  {z : ∀ i, Fin (R i).length → ℂ} {z' : ∀ i, Fin (R' i).length → ℂ}
  (hD : HEq D D') (hR : HEq R R') (hδ : HEq δ δ') (hz : HEq z z')

set_option quotPrecheck false in
local notation "eG" => (reindex (R := F.Carrier) (finCongr h)).toMonoidHom

set_option maxHeartbeats 1000000 in
/-- Transport the coarse source of induction in stages along the total-rank
cast and the equality of the refining data. -/
def coarseStagesSourceRankCast :
    letI := T.topology
    (induced T D (innerBlocks T D R δ z) 0).representation.Equiv
      ((induced T D' (innerBlocks T D' R' δ' z') 0).representation.comp eG) := by
  let := T.topology
  subst N'
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hδ
  obtain rfl := eq_of_heq hz
  exact Representation.Equiv.refl _

set_option maxHeartbeats 1000000 in
/-- Transport the flattened source along the total-rank cast and the
equality of the refining data. -/
def coarseStagesFlatRankCast :
    letI := T.topology
    (induced T (D.flatten R) (flattenedSmoothFamily F T D R δ) (flatParameter D R z)).representation.Equiv
      ((induced T (D'.flatten R') (flattenedSmoothFamily F T D' R' δ')
        (flatParameter D' R' z')).representation.comp eG) := by
  let := T.topology
  subst N'
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hδ
  obtain rfl := eq_of_heq hz
  exact Representation.Equiv.refl _

set_option maxHeartbeats 1400000 in
/-- Entry-preserving rank transport commutes with induction in stages. -/
theorem coarseStagesRankCast_coarseStagesEquiv
    (f : induced T D (innerBlocks T D R δ z) 0) :
    letI := T.topology
    coarseStagesFlatRankCast T h hD hR hδ hz (coarseStagesEquiv T D R δ z f) =
      coarseStagesEquiv T D' R' δ' z' (coarseStagesSourceRankCast T h hD hR hδ hz f) := by
  let := T.topology
  subst N'
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hδ
  obtain rfl := eq_of_heq hz
  rfl

end RankTransport

end Langlands.NormalizedIntertwining

namespace Langlands.Shahidi

open GeneralLinear Geometric NormalizedIntertwining Parabolic Whittaker

universe uF uV u

/-- Shapes identified by a rank cast have heterogeneous equality. -/
theorem shape_heq_of_rankCast {d d' : ℕ} (h : d = d')
    {B : BlockShape d} {B' : BlockShape d'} (hB : B.rankCast h = B') :
    HEq B B' := by
  subst d'
  exact heq_of_eq hB

/-- Equality of refinements follows from equality at corresponding slots. -/
theorem refinement_heq_of_cast
    {d d' : ℕ} (h : d = d') {B : BlockShape d} {B' : BlockShape d'} (hB : HEq B B')
    {S : BlockRefinement B} {S' : BlockRefinement B'} (hl : B.length = B'.length)
    (hS : ∀ i, HEq (S i) (S' (Fin.cast hl i))) : HEq S S' := by
  subst d'
  obtain rfl := eq_of_heq hB
  exact heq_of_eq (funext fun i => eq_of_heq (hS i))

/-- Pointwise equality of a family over equal refinements gives equality of the families. -/
theorem refinedFamily_heq_of_cast (V : {n : ℕ} → BlockShape n → Sort u)
    {d d' : ℕ} (h : d = d') {B : BlockShape d} {B' : BlockShape d'} (hB : HEq B B')
    {S : BlockRefinement B} {S' : BlockRefinement B'} (hS : HEq S S')
    {π : ∀ i, V (S i)} {π' : ∀ i, V (S' i)}
    (hl : B.length = B'.length)
    (hπ : ∀ i, HEq (π i) (π' (Fin.cast hl i))) : HEq π π' := by
  subst d'
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hS
  exact heq_of_eq (funext fun i => eq_of_heq (hπ i))

/-- Identify smooth block families on equal rank-transported shapes slot by slot. -/
theorem blocks_heq_of_rankCast {p : ℕ} [Fact p.Prime]
    {F : PadicField.{uF} p} (T : F.TopologicalData)
    {d d' : ℕ} (h : d = d') {B : BlockShape d} {B' : BlockShape d'} (hB : HEq B B')
    {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}
    (hl : B.length = B'.length)
    (hπ : ∀ i, HEq (π i) (π' (Fin.cast hl i))) : HEq π π' := by
  subst d'
  obtain rfl := eq_of_heq hB
  exact heq_of_eq (funext fun i => eq_of_heq (hπ i))

section FirstPair

variable {a b c : ℕ}

local notation "A[" x "]" => Nat.succ x
local notation "D" => twoBlockShape (a + 1 + b) c
local notation "D'" => twoBlockShape (b + 1 + a) c
local notation "R" => rightRefinement (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "R'" => rightRefinement (A[b]) (A[a]) (A[c])
  (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c)
local notation "w" => firstPairSwapFamily (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "R_w" => blockDiagonalRefinement D R w

/-- The ambient rank cast after exchanging the two leading factors. -/
theorem firstPairSwapRank (a b c : ℕ) :
    A[a] + A[b] + A[c] = A[b] + A[a] + A[c] :=
  congrArg (· + A[c]) (Nat.add_comm (A[a]) (A[b]))

private theorem firstPairSwapOuter_heq : HEq D D' := by
  apply shape_heq_of_rankCast (firstPairSwapRank a b c)
  refine BlockShape.ext_of_size rfl ?_
  intro i
  fin_cases i
  · exact Nat.add_comm (A[a]) (A[b])
  · rfl

private theorem firstPairSwapInner_heq (i : Fin 2) : HEq (R_w i) (R' i) := by
  fin_cases i
  · apply shape_heq_of_rankCast (Nat.add_comm (A[a]) (A[b]))
    refine BlockShape.ext_of_size rfl ?_
    intro j
    fin_cases j <;> rfl
  · apply heq_of_eq
    refine BlockShape.ext_of_size rfl ?_
    intro j
    fin_cases j
    rfl

private theorem firstPairSwapRefinement_heq : HEq R_w R' :=
  refinement_heq_of_cast (firstPairSwapRank a b c) firstPairSwapOuter_heq rfl
    firstPairSwapInner_heq

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
  (σ₁ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[a]) F.Carrier))
  (σ₂ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[b]) F.Carrier))
  (σ₃ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[c]) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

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

set_option maxHeartbeats 1200000 in
private theorem firstPairSwapBlocks_heq : HEq δ_w δ' := by
  apply refinedFamily_heq_of_cast (fun B => Blocks.{uF, max uF uV} T B) (firstPairSwapRank a b c)
    firstPairSwapOuter_heq firstPairSwapRefinement_heq rfl
  intro i
  fin_cases i
  · apply blocks_heq_of_rankCast T (Nat.add_comm (A[a]) (A[b]))
      (firstPairSwapInner_heq (a := a) (b := b) (c := c) 0) rfl
    intro j
    fin_cases j <;> rfl
  · apply blocks_heq_of_rankCast T (rfl : A[c] = A[c])
      (firstPairSwapInner_heq (a := a) (b := b) (c := c) 1) rfl
    intro j
    fin_cases j
    rfl

private theorem firstPairSwapParameters_heq : HEq z_w z' := by
  apply refinedFamily_heq_of_cast (fun B => Fin B.length → ℂ) (firstPairSwapRank a b c)
    firstPairSwapOuter_heq firstPairSwapRefinement_heq rfl
  intro i
  fin_cases i <;> apply heq_of_eq <;> funext j <;> fin_cases j <;> rfl

set_option hygiene false in
set_option quotPrecheck false in
local notation "hδ" => firstPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃
local notation "hz" => firstPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃

set_option maxHeartbeats 1300000 in
/-- Transport the coarse swapped data to the bracketing \((BA)C\). -/
def firstPairSwapSourceRankCast :=
  coarseStagesSourceRankCast.{uF, max uF uV} T (firstPairSwapRank a b c)
    firstPairSwapOuter_heq firstPairSwapRefinement_heq hδ hz

set_option maxHeartbeats 1300000 in
/-- Transport the flat swapped data in stages to the flat realization of \((BA)C\). -/
def firstPairSwapFlatRankCast :=
  coarseStagesFlatRankCast.{uF, max uF uV} T (firstPairSwapRank a b c)
    firstPairSwapOuter_heq firstPairSwapRefinement_heq hδ hz

private abbrev twistFactor {d : ℕ}
    (σ : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier))
    (s : ℂ) : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier) :=
  letI := T.topology
  SmoothRep.twist (T.determinantComplexPower d s) (T.isOpen_ker_determinantComplexPower d s) σ

set_option hygiene false in
set_option quotPrecheck false in
local notation "E₁" => firstPairSwapSourceRankCast.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "E₂" => firstPairSwapFlatRankCast.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "K" => firstPairStagesFlatCast.{uF, uV} F T σ₂ σ₁ σ₃ s₂ s₁ s₃

set_option maxHeartbeats 1800000 in
/-- The first adjacent target in stages is the ordered Jacquet section
for \(B,A,C\) after entry-preserving rank transport. -/
theorem firstPairSwapTargetStages
    (f : induced T D (innerBlocks T D R_w δ_w z_w) 0) :
    letI := T.topology
    (by
      with_reducible_and_instances
        exact K (E₂ (coarseStagesEquiv T D R_w δ_w z_w f)) =
          leftNestedToFlat.{uF, uV} F T (twistFactor F T σ₂ s₂) (twistFactor F T σ₁ s₁)
            (twistFactor F T σ₃ s₃)
            (firstPairStagesToNested.{uF, uV} F T σ₂ σ₁ σ₃ s₂ s₁ s₃ (E₁ f))
    : Prop) := by
  let := T.topology
  have hr := coarseStagesRankCast_coarseStagesEquiv.{uF, max uF uV} T (firstPairSwapRank a b c)
    firstPairSwapOuter_heq firstPairSwapRefinement_heq hδ hz f
  have hk := firstPairStagesFlatCast_coarseStagesEquiv.{uF, uV} F T σ₂ σ₁ σ₃ s₂ s₁ s₃ (E₁ f)
  unfold firstPairSwapFlatRankCast
  unfold firstPairSwapSourceRankCast at hk ⊢
  with_reducible_and_instances exact (congrArg (fun x => K x) hr).trans hk

end FirstPair

end Langlands.Shahidi
