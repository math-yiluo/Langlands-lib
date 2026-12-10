import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
import Langlands.Representation.Shahidi.LeviJacquetFlatLastSwap
import Langlands.Representation.Shahidi.LeviJacquetPairFunctionalTransport

/-! # Two-block section transports for adjacent swaps -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear Geometric NormalizedIntertwining Parabolic Whittaker

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- Identify section models at a fixed parameter when the inducing families agree. -/
def inducedFamilyEqEquiv {T : F.TopologicalData} {N : ℕ} (C : BlockShape N)
    {π ρ : Blocks.{uF, uV} T C} (h : π = ρ) (s : Fin C.length → ℂ) :
    letI := T.topology
    (induced T C π s).representation.Equiv (induced T C ρ s).representation :=
  letI := T.topology
  T.normalizedProductInductionFamilyEqEquiv C (congrArg (fun δ => twistedBlocks T C δ s) h)

/-- Equality of inducing families transports a section by heterogeneous equality. -/
theorem inducedFamilyEqEquiv_apply_heq {T : F.TopologicalData} {N : ℕ} (C : BlockShape N)
    {π ρ : Blocks.{uF, uV} T C} (h : π = ρ) (s : Fin C.length → ℂ) (f : induced T C π s) :
    letI := T.topology
    HEq (inducedFamilyEqEquiv C h s f) f := by
  subst ρ
  rfl

private theorem induced_heq_of_rankShape_compactRestriction
    {T : F.TopologicalData} {m n : ℕ} {S : BlockShape m} {Q : BlockShape n}
    (h : m = n) (hS : S = Q.rankCast h.symm)
    {π : Blocks.{uF, uV} T S} {ρ : Blocks.{uF, uV} T Q}
    (hρ : (hS ▸ π : Blocks T (Q.rankCast h.symm)) = ρ)
    {s : Fin S.length → ℂ} {t : Fin Q.length → ℂ}
    (ht : (hS ▸ s : Fin (Q.rankCast h.symm).length → ℂ) = t)
    {f : induced T S π s} {g : induced T Q ρ t}
    (hk : ∀ k : maximalCompact T n,
      blockTensorRankShapeEquiv Q h hS hρ
        (compactRestriction f (maximalCompactRankCast h.symm k)) = compactRestriction g k) :
    HEq f g := by
  subst m
  subst S
  subst ρ
  change s = t at ht
  subst t
  exact heq_of_eq (compactRestriction_injective s (funext hk))

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology

private theorem productEquiv_apply_of_heq {N : ℕ} (C : BlockShape N)
    {σ σ' : Blocks.{uF, uV} T C} (hσ : σ = σ')
    {W : Fin C.length → Type uW} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {ω : ∀ i, Representation ℂ (GeneralLinear (C.size i) F.Carrier) (W i)}
    (e : ∀ i, (σ i).representation.Equiv (ω i))
    (e' : ∀ i, (σ' i).representation.Equiv (ω i))
    (he : ∀ i, HEq (e i) (e' i))
    {x : (((T).normalizedProductInductionFunctor C).obj σ).obj}
    {y : (((T).normalizedProductInductionFunctor C).obj σ').obj}
    (hxy : HEq x y) :
    (T).normalizedProductInducedEquiv C e x = (T).normalizedProductInducedEquiv C e' y := by
  subst σ'
  have h : e = e' := funext fun i => eq_of_heq (he i)
  subst e'
  obtain rfl := eq_of_heq hxy
  rfl

private theorem familyEqEquiv_apply_heq {N : ℕ} (C : BlockShape N)
    {σ σ' : Blocks.{uF, uV} T C} (hσ : σ = σ')
    (x : (((T).normalizedProductInductionFunctor C).obj σ).obj) :
    HEq x (((T).normalizedProductInductionFamilyEqEquiv C hσ) x) := by
  subst σ'
  rfl

private theorem orderedInnerEquiv_familyEq_apply_of_heq {N : ℕ} {C D : BlockShape N}
    (R : BlockRefinement D)
    (e : ((i : Fin D.length) × Fin (R i).length) ≃ Fin C.length)
    (hs : ∀ a, (R a.1).size a.2 = C.size (e a))
    (σ : Blocks.{uF, uV} T C) (i : Fin D.length)
    {Q : BlockShape (D.size i)} (h : R i = Q)
    (ρ : Blocks.{uF, uV} T Q)
    (hρ : orderedRefinementInnerFamily F T R e hs σ i = h.symm ▸ ρ)
    {δ : Blocks.{uF, uV} T (R i)} (hδ : orderedRefinementInnerFamily F T R e hs σ i = δ)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {ω : Representation ℂ (GeneralLinear (D.size i) F.Carrier) W}
    (L : ((T).normalizedProductInduced Q (fun j => (ρ j).representation)).Equiv ω)
    {x : (((T).normalizedProductInductionFunctor (R i)).obj δ).obj}
    {y : (((T).normalizedProductInductionFunctor Q).obj ρ).obj}
    (hxy : HEq x y) :
    equivTrans (equivSymm ((T).normalizedProductInductionFamilyEqEquiv (R i) hδ))
      (orderedInnerEquiv F T R e hs σ i h ρ hρ L) x = L y := by
  subst Q
  change orderedRefinementInnerFamily F T R e hs σ i = ρ at hρ
  subst ρ
  subst δ
  obtain rfl := eq_of_heq hxy
  rfl

section Pair

variable {m n : ℕ}
  (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "ha" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos n
local notation "D" => twoBlocks (m + 1) (n + 1) ha hb
local notation "πAB" => Classification.twoBlockFactors ha hb A B
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)

set_option maxHeartbeats 1800000 in
/-- The exchanged section agrees with the permuted section under transport of
rank, block shape, inducing family, and parameter. -/
theorem exchangedVector_heq (s : Fin 2 → ℂ)
    (g : induced T (permutedShape D τ) (permutedBlocks τ πAB) (permutedParameter (B := D) τ s)) :
    HEq (exchangedVector A B s g) g :=
  induced_heq_of_rankShape_compactRestriction («T» := T)
    (s := exchangedParameter s) (t := permutedParameter (B := D) τ s)
    (Nat.add_comm (n + 1) (m + 1)) (exchangedShape_eq m n) (exchangedBlocks_eq A B)
    (exchangedParameter_cast (m := m) (n := n) s) (exchangedVector_compactRestriction A B s g)

private abbrev twistFactor {d : ℕ}
    (σ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier)) (z : ℂ) :=
  SmoothRep.twist ((T).determinantComplexPower d z) ((T).isOpen_ker_determinantComplexPower d z) σ

local notation "AB" => pairSmoothFamily T A B
local notation "AB[" s "]" => pairSmoothFamily T (twistFactor A (s 0)) (twistFactor B (s 1))

/-- The bundled stage pair and the classification pair give the same inducing family. -/
theorem pairSmoothFamily_eq_twoBlockFactors : (AB : Blocks T D) = πAB := by
  funext i
  fin_cases i <;> rfl

private theorem twistedTwoBlockFactors_eq (s : Fin 2 → ℂ) :
    twistedBlocks T D πAB s = AB[s] := by
  funext i
  fin_cases i <;> rfl

open private twistedPairBlockEquiv from Langlands.Representation.Shahidi.LeviJacquetPairFunctionalTransport

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem twistedPairSourceEquiv_eq_pairSmoothFamilyProductEquiv
    (s : Fin 2 → ℂ) (f : induced T D πAB s)
    (g : (((T).normalizedProductInductionFunctor D).obj AB[s]).obj) (hfg : HEq f g) :
    twistedPairSourceEquiv A B s f =
      pairSmoothFamilyProductEquiv T ha hb (twistFactor A (s 0)) (twistFactor B (s 1)) g := by
  unfold twistedPairSourceEquiv pairSmoothFamilyProductEquiv
  apply productEquiv_apply_of_heq D (twistedTwoBlockFactors_eq A B s)
    (ω := pairFamily (twistFactor A (s 0)).representation (twistFactor B (s 1)).representation)
    (twistedPairBlockEquiv A B s) (x := f) (y := g) (hxy := hfg)
  intro i
  fin_cases i <;> rfl

end Pair

section Stages

variable {a b c : ℕ}
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "AB" => twoBlockShape a b
local notation "BC" => twoBlockShape b c
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos a) (Nat.succ_pos b) σ₁ σ₂
local notation "πBC" => Classification.twoBlockFactors (Nat.succ_pos b) (Nat.succ_pos c) σ₂ σ₃
local notation "zAB" => (![s₁, s₂] : Fin 2 → ℂ)
local notation "zBC" => (![s₂, s₃] : Fin 2 → ℂ)

local notation "R_L" => rightRefinement (a + 1) (b + 1) (c + 1)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "R_R" => leftRefinement (a + 1) (b + 1) (c + 1)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "C_L" => threeBlocksRight (a + 1) (b + 1) (c + 1)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "C_R" => threeBlocks (a + 1) (b + 1) (c + 1)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "D_L" => twoBlockShape (a + 1 + b) c
local notation "D_R" => twoBlockShape a (b + 1 + c)
local notation "e_L" => rightLabelEquiv (a + 1) (b + 1) (c + 1)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "e_R" => leftLabelEquiv (a + 1) (b + 1) (c + 1)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "h_L" => rightLabelEquiv_size (a + 1) (b + 1) (c + 1)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "h_R" => leftLabelEquiv_size (a + 1) (b + 1) (c + 1)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "A₁" => twistFactor σ₁ s₁
local notation "A₂" => twistFactor σ₂ s₂
local notation "A₃" => twistFactor σ₃ s₃
local notation "σ₀" => threeBlockSmoothFamily A₁ A₂ A₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ_L" => firstPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ_R" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "u_L" => firstPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "u_R" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃

open private leftFactorEquiv leftPairEquiv leftPairShape
  rightFactorEquiv rightPairEquiv rightPairShape
  from Langlands.Representation.Shahidi.JacquetThreeBlockRegrouping
open private firstPairStagesInnerFamily_eq from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
open private lastPairStagesInnerFamily_eq from Langlands.Representation.Shahidi.LeviJacquetFlatLastSwap

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The pair factor of `(AB)C` reads a section in the literal twisted product. -/
theorem firstPairStagesFactors_pair_apply
    (f : induced T (R_L 0) (δ_L 0) (u_L 0)) (g : induced T AB πAB zAB)
    (hfg : HEq f g) :
    HEq (firstPairStagesFactors.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ 0 f)
      (twistedPairSourceEquiv σ₁ σ₂ zAB g) := by
  let e := (T).normalizedProductInductionFamilyEqEquiv AB
    (twistedTwoBlockFactors_eq σ₁ σ₂ zAB)
  let y := e g
  have hgy := familyEqEquiv_apply_heq AB (twistedTwoBlockFactors_eq σ₁ σ₂ zAB) g
  refine HEq.trans ?_ (heq_of_eq (twistedPairSourceEquiv_eq_pairSmoothFamilyProductEquiv
    σ₁ σ₂ zAB g y hgy).symm)
  let ρ := pairSmoothFamily T A₁ A₂
  have hs := leftPairShape (a := a) (b := b) (c := c)
  have hρ : orderedRefinementInnerFamily F T (B := C_L) (D := D_L) R_L e_L h_L σ₀ 0 =
      hs.symm ▸ ρ := by
    funext j
    fin_cases j <;> rfl
  have hδ := firstPairStagesInnerFamily_eq.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ 0
  have h := orderedInnerEquiv_familyEq_apply_of_heq (C := C_L) (D := D_L) R_L e_L h_L σ₀
    0 hs ρ hρ hδ (pairSmoothFamilyProductEquiv T (Nat.succ_pos a) (Nat.succ_pos b) A₁ A₂)
    (x := f) (y := y) (hfg.trans hgy)
  delta firstPairStagesFactors leftNestedFactorEquiv leftFactorEquiv leftPairEquiv
  exact heq_of_eq h

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The pair factor of `A(BC)` reads a section in the literal twisted product. -/
theorem lastPairStagesFactors_pair_apply
    (f : induced T (R_R 1) (δ_R 1) (u_R 1)) (g : induced T BC πBC zBC)
    (hfg : HEq f g) :
    HEq (lastPairStagesFactors.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ 1 f)
      (twistedPairSourceEquiv σ₂ σ₃ zBC g) := by
  let e := (T).normalizedProductInductionFamilyEqEquiv BC
    (twistedTwoBlockFactors_eq σ₂ σ₃ zBC)
  let y := e g
  have hgy := familyEqEquiv_apply_heq BC (twistedTwoBlockFactors_eq σ₂ σ₃ zBC) g
  refine HEq.trans ?_ (heq_of_eq (twistedPairSourceEquiv_eq_pairSmoothFamilyProductEquiv
    σ₂ σ₃ zBC g y hgy).symm)
  let ρ := pairSmoothFamily T A₂ A₃
  have hs := rightPairShape (a := a) (b := b) (c := c)
  have hρ : orderedRefinementInnerFamily F T (B := C_R) (D := D_R) R_R e_R h_R σ₀ 1 =
      hs.symm ▸ ρ := by
    funext j
    fin_cases j <;> rfl
  have hδ := lastPairStagesInnerFamily_eq.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ 1
  have h := orderedInnerEquiv_familyEq_apply_of_heq (C := C_R) (D := D_R) R_R e_R h_R σ₀
    1 hs ρ hρ hδ (pairSmoothFamilyProductEquiv T (Nat.succ_pos b) (Nat.succ_pos c) A₂ A₃)
    (x := f) (y := y) (hfg.trans hgy)
  delta lastPairStagesFactors rightNestedFactorEquiv rightFactorEquiv rightPairEquiv
  exact heq_of_eq h

end Stages

end Langlands.Shahidi
