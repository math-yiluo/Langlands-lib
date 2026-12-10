import Langlands.Representation.Shahidi.LeviJacquetStagesRegrouping

/-! # Flat sections under Jacquet regrouping -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Parabolic Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology

private theorem flatRankCast_symm_heq {n n' : ℕ} (h : n = n') (B : BlockShape n)
    (σ : Blocks.{uF, uV} T B)
    (f : type_of% ((T).normalizedProductInducedRankCastEquiv B h
      (fun i => (σ i).representation) 0)) :
    HEq (((T).normalizedProductInducedRankCastEquiv B h
      (fun i => (σ i).representation)).symm f) f := by
  subst n'
  apply heq_of_eq
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rfl

variable {a b c : ℕ}
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))

local notation "B_L" => threeBlocksRight a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "σ₀" => threeBlockSmoothFamily σ₁ σ₂ σ₃
local notation "h" => Nat.add_assoc a.succ b.succ c.succ

set_option hygiene false in
set_option quotPrecheck false in
local notation "L" => leftNestedToFlat.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "R" => rightNestedToFlat.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "G" =>
  threeBlockJacquetRegrouping.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃

/-- Entry-preserving transport between the two parenthesized ambient
ranks of the ordered flat normalized product. -/
def threeBlockFlatRankReassociation :=
  (T).normalizedProductInducedRankCastEquiv B_L h (fun i => (σ₀ i).representation)

set_option hygiene false in
set_option quotPrecheck false in
local notation "E" => threeBlockFlatRankReassociation.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃

set_option maxHeartbeats 1500000 in
private theorem threeBlockJacquetRegrouping_flat_heq (f : type_of% ((L).symm 0)) :
    HEq (R (G f)) (L f) := by
  let flattenLeft := L
  let flattenRight := R
  let rankCast := E
  let x := flattenLeft f
  have hr := flattenRight.apply_symm_apply (rankCast.symm x)
  have he := flatRankCast_symm_heq F h B_L σ₀ x
  have hg : G f = flattenRight.symm (rankCast.symm x) := rfl
  have h₁ := congrArg (fun z => flattenRight z) hg
  exact (heq_of_eq (h₁.trans hr)).trans he

set_option hygiene false in
set_option quotPrecheck false in
local notation "L₀" =>
  leftNestedToFlatCanonical.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "R₀" =>
  rightNestedToFlatCanonical.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "G₀" =>
  leviJacquetRegrouping.{uF, uV} F (a := a) (b := b) (c := c)
    σ₁.representation σ₂.representation σ₃.representation σ₁.isSmooth σ₂.isSmooth σ₃.isSmooth

set_option maxHeartbeats 2200000 in
/-- Both ordered flattenings of a section agree under Jacquet regrouping
and entry-preserving rank transport. -/
theorem leviJacquetRegrouping_flat_heq (f : type_of% ((L₀).symm 0)) :
    HEq (R₀ (G₀ f)) (L₀ f) := by
  have hf := threeBlockJacquetRegrouping_flat_heq.{uF, uV} F (a := a) (b := b) (c := c)
    (SmoothRep.of σ₁.representation σ₁.isSmooth)
    (SmoothRep.of σ₂.representation σ₂.isSmooth)
    (SmoothRep.of σ₃.representation σ₃.isSmooth)
  unfold leviJacquetRegrouping leftNestedToFlatCanonical rightNestedToFlatCanonical
  dsimp +instances only [id, SmoothRep.of, SmoothRep.representation, Rep.of,
    SmoothRep.instAddCommGroupVObjRepSmoothRepProperty, SmoothRep.instModuleVObjRepSmoothRepProperty,
    twoBlockInduced, twoBlockShape, PadicField.canonicalNormalizedProductInduced,
    Nat.succ_eq_add_one] at hf f ⊢
  with_reducible_and_instances exact hf f

end Langlands.Shahidi
