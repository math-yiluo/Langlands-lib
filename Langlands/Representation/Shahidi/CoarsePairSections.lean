import Langlands.Representation.Shahidi.CoarsePairIntegral
import Langlands.Representation.Shahidi.LeviJacquetInducedStagesRank

/-! # The ordered source section of the coarse pair exchange -/
/-! # The coarse exchange in the literal pair model -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric NormalizedIntertwining Parabolic Whittaker

universe uF uV uW uX

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
open private pairSecondZeroTwistEquiv mixedTwistPairFactors
  from Langlands.Representation.Shahidi.CoarsePairIntegral
open private twistedPairBlockEquiv
  from Langlands.Representation.Shahidi.LeviJacquetPairFunctionalTransport

private theorem productEquiv_trans_apply {N : ℕ} (D : BlockShape N)
    {V : Fin D.length → Type uV} {W : Fin D.length → Type uW} {X : Fin D.length → Type uX}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    {α : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (V i)}
    {β : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (W i)}
    {γ : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (X i)}
    (e : ∀ i, (α i).Equiv (β i)) (q : ∀ i, (β i).Equiv (γ i))
    (f : type_of% (((T).normalizedProductInducedEquiv D e).symm 0)) :
    (T).normalizedProductInducedEquiv D (fun i => (e i).trans (q i)) f =
      (T).normalizedProductInducedEquiv D q ((T).normalizedProductInducedEquiv D e f) := by
  exact DFunLike.congr_fun ((T).normalizedProductInducedMap_comp D
    (fun i => (e i).toIntertwiningMap) (fun i => (q i).toIntertwiningMap)) f

private theorem productEquiv_trans_symm_apply {N : ℕ} (D : BlockShape N)
    {V : Fin D.length → Type uV} {W : Fin D.length → Type uW} {X : Fin D.length → Type uX}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    {α : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (V i)}
    {β : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (W i)}
    {γ : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (X i)}
    (e : ∀ i, (α i).Equiv (β i)) (q : ∀ i, (γ i).Equiv (β i))
    (f : type_of% (((T).normalizedProductInducedEquiv D e).symm 0)) :
    (T).normalizedProductInducedEquiv D q
      ((T).normalizedProductInducedEquiv D (fun i => (e i).trans (q i).symm) f) =
        (T).normalizedProductInducedEquiv D e f := by
  have h := (productEquiv_trans_apply F D (fun i => (e i).trans (q i).symm) q f).symm
  have he (i : Fin D.length) : ((e i).trans (q i).symm).trans (q i) = e i := by
    apply Representation.Equiv.ext
    funext x
    exact (q i).apply_symm_apply (e i x)
  simpa only [he] using h

private theorem productEquiv_apply_heq_of_id {N : ℕ} (D : BlockShape N)
    {V : Fin D.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {α β : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (V i)}
    (h : α = β) (q : ∀ i, (α i).Equiv (β i))
    (hq : ∀ i, (q i).toLinearMap = LinearMap.id)
    (f : type_of% (((T).normalizedProductInducedEquiv D q).symm 0)) :
    HEq ((T).normalizedProductInducedEquiv D q f) f := by
  subst β
  have hq' : (fun i => (q i).toIntertwiningMap) = fun i => Representation.IntertwiningMap.id (α i) := by
    funext i
    apply DFunLike.ext
    intro x
    exact LinearMap.congr_fun (hq i) x
  refine heq_of_eq ?_
  change ((T).normalizedProductInducedMap D (fun i => (q i).toIntertwiningMap)) f = f
  rw [hq', (T).normalizedProductInducedMap_id]
  rfl

section Pair

variable {m n : ℕ} (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier)) (s : ℂ)

local notation "D" => twoBlockShape m n
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) A B
local notation "z" => (![s, 0] : Fin 2 → ℂ)

set_option maxHeartbeats 1500000 in
private theorem mixedTwistPairFactors_apply (f : induced T D πAB z) :
    HEq ((T).normalizedProductInducedEquiv D (mixedTwistPairFactors F A B s) f)
      (twistedPairSourceEquiv A B z f) := by
  refine (heq_of_eq (productEquiv_trans_apply F D (twistedPairBlockEquiv A B z)
    (pairSecondZeroTwistEquiv F A B s) f)).trans ?_
  have hB : (factorTwist F T B 0).representation = B.representation :=
    twistedBlocks_zero_representation' T («D» := D) πAB 1
  have hlinear :
      ∀ i : Fin 2, (pairSecondZeroTwistEquiv F A B s i).toLinearMap = LinearMap.id := by
    intro i
    fin_cases i <;> rfl
  have hfamily :
      pairFamily (factorTwist F T A s).representation (factorTwist F T B 0).representation =
        pairFamily (factorTwist F T A s).representation B.representation := by
    rw [hB]
  exact productEquiv_apply_heq_of_id F D hfamily (pairSecondZeroTwistEquiv F A B s)
    hlinear (twistedPairSourceEquiv A B z f)

local notation "R" => mixedTwistPairFactors F A B s

set_option maxHeartbeats 1500000 in
private theorem mixedTwistPairFactors_cancel
    {V : Fin 2 → Type uW} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {α : ∀ i, Representation ℂ (GeneralLinear ((D).size i) F.Carrier) (V i)}
    (e : ∀ i : Fin 2, (α i).Equiv
      (pairFamily (factorTwist F T A s).representation B.representation i))
    (f : type_of% (((T).normalizedProductInducedEquiv D e).symm 0)) :
    HEq (twistedPairSourceEquiv A B z
      ((T).normalizedProductInducedEquiv D (fun i => (e i).trans (R i).symm) f))
      ((T).normalizedProductInducedEquiv D e f) := by
  let g : induced T D πAB z :=
    (T).normalizedProductInducedEquiv D (fun i => (e i).trans (R i).symm) f
  have h := (mixedTwistPairFactors_apply F A B s g).symm
  have hc : (T).normalizedProductInducedEquiv D R g =
      (T).normalizedProductInducedEquiv D e f :=
    productEquiv_trans_symm_apply F D e R f
  rw [hc] at h
  exact h

set_option maxHeartbeats 1500000 in
private theorem mixedTwistPairFactors_cancel_zero
    (Y : Blocks.{uF, uW} T D)
    (P : ∀ i : Fin 2, (Y i).representation.Equiv
      (pairFamily (factorTwist F T A s).representation B.representation i))
    (f : induced T D Y 0) :
    HEq (twistedPairSourceEquiv A B z
      ((T).normalizedProductInducedEquiv D
        (fun i => ((zeroTwistEquiv T Y i).trans (P i)).trans (R i).symm) f))
      (zeroTwistPairProductEquiv F (m := m) (n := n)
        («π₁» := (factorTwist F T A s).representation) («π₂» := B.representation) P f) := by
  let e (i : Fin 2) := (zeroTwistEquiv T Y i).trans (P i)
  have h₁ := mixedTwistPairFactors_cancel F (m := m) (n := n) A B s
    (α := fun i => (twistedBlocks T D Y 0 i).representation) e f
  have h₂ := productEquiv_trans_apply F D (zeroTwistEquiv T Y) P f
  exact h₁.trans (heq_of_eq h₂)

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
local notation "z" => (![s₁, 0] : Fin 2 → ℂ)

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "u" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "Y" => innerBlocks T D S δ u
local notation "BC" => twoBlockProductSmoothRep F («m» := b) («n» := c)
  (factorTwist F T (d := b + 1) σ₂ s₂) (factorTwist F T (d := c + 1) σ₃ s₃)

set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => lastPairStagesFactors.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option hygiene false in
set_option quotPrecheck false in
local notation "Q₀" => zeroTwistPairProductEquiv F (m := a) (n := b + 1 + c)
  («π₁» := (factorTwist F T (d := a + 1) σ₁ s₁).representation)
  («π₂» := (BC).representation) P

local notation "YSrc" => induced T D Y 0

set_option hygiene false in
set_option quotPrecheck false in
local notation "Eₛ" => firstPastPairCoarsePairSource.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 1500000 in
/-- The coarse source section in the ordered product of the twisted first
factor and the normalized product of the other two factors. -/
def firstPastPairCoarseSourceSectionEquiv := Q₀

set_option maxHeartbeats 1500000 in
/-- The two-parameter source, read in the ordered product, agrees with
removing the zero outer twists and reading the stage factors. -/
theorem firstPastPairCoarsePairSource_read (f : YSrc) :
    (by
      with_reducible_and_instances
        exact HEq (twistedPairSourceEquiv σ₁ BC z (Eₛ f))
          (firstPastPairCoarseSourceSectionEquiv.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f)
    : Prop) := by
  let hπ : (BC).representation = (T).normalizedProductInduced (twoBlockShape b c)
      (pairFamily (factorTwist F T (d := b + 1) σ₂ s₂).representation
        (factorTwist F T (d := c + 1) σ₃ s₃).representation) := rfl
  let Q : ∀ i : Fin 2, (Y i).representation.Equiv
      (pairFamily (factorTwist F T (d := a + 1) σ₁ s₁).representation (BC).representation i) := by
    rw [hπ]
    exact P
  have h := mixedTwistPairFactors_cancel_zero F (m := a) (n := b + 1 + c) σ₁ BC s₁ Y Q f
  dsimp only [firstPastPairCoarsePairSource, firstPastPairCoarsePairFactors,
    firstPastPairCoarseSourceSectionEquiv]
  dsimp only [Q, hπ] at h
  exact h

end CoarseExchange

end Langlands.Shahidi
