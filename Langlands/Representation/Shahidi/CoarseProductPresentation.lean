import Langlands.Representation.Shahidi.CoarseSliceConvergence
import Langlands.Representation.NormalizedIntertwining.RefinementPresentationPullback
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # The unnormalized exchange with a possibly reducible induced block -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open Filter GeneralLinear Geometric HarmonicAnalysis MeasureTheory NormalizedIntertwining
  Parabolic RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

/-- The exchange integral admits a rational presentation for a family of
blocks realized as inductions of irreducibles with fixed real twists. -/
def HasExchangePresentation {N : ℕ} (B : BlockShape N) (π : Blocks.{uF, max uF uV} T B)
    (w : Equiv.Perm (Fin B.length)) (ν : AdditiveHaarMeasure F.Carrier) : Prop :=
  ∃ P : RationalFamily π (permutedBlocks w π) id (permutedParameter w),
    IsUnnormalizedPresentation («T» := T) (B := B) ν.measure w π P

set_option maxHeartbeats 1500000 in
theorem hasExchangePresentation_of_stages {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
    (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, max uF uV} T (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (w : Equiv.Perm (Fin B.length))
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (hδ : ∀ i j, (δ i j).IsIrreducible ∧ (δ i j).IsAdmissible)
    (e : ∀ i, (π i).representation.Equiv
      (innerBlocks T B S δ (fun i j => (v i j : ℂ)) i).representation) :
    HasExchangePresentation F B π w ν.val := by
  let E := refinementIsoOfStages T B S π δ v e
  let ρ := flattenedSmoothFamily F T B S δ
  have hρ : ∀ i, (ρ i).IsIrreducible ∧ (ρ i).IsAdmissible := fun i =>
    let j := (B.flattenBlockEquiv S).symm i
    hδ j.1 j.2
  have hπ : ∀ i, (π i).IsAdmissible := fun i =>
    isAdmissible_of_equiv (e i).symm (induced_isAdmissible T (fun j => (hδ i j).2) _)
  obtain ⟨P, hP⟩ := unnormalizedPresentationExistence_proof.{uF, uV} p F ψ ν N (B.flatten S)
    ρ hρ (refinedPermutation B S w)
  have hreg := exists_regular_refinedParameter_of_unnormalized T B S w δ v P hP
  let := ν.val.isAddHaar
  exact ⟨refinementPullback T B S w π δ v E P hreg,
    isUnnormalizedPresentation_refinementPullback T B S w π δ v E P hreg hP hπ⟩

variable {a b c : ℕ}

local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (r₂ r₃ : ℝ)

local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ (r₂ : ℂ)
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ (r₃ : ℂ)
local notation "BC" => twoBlockProductSmoothRep F (m := b) (n := c) τ₂ τ₃
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos a)
  (Nat.succ_pos (b + 1 + c)) σ₁ BC
local notation "w" => Equiv.swap (0 : Fin 2) 1
set_option hygiene false in
set_option quotPrecheck false in
local notation "ρ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
/-- The second block may be a reducible product. Only the original three
blocks are required to be irreducible and admissible. -/
theorem firstPastPairPresentation
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (h₁ : σ₁.IsIrreducible ∧ σ₁.IsAdmissible)
    (h₂ : σ₂.IsIrreducible ∧ σ₂.IsAdmissible)
    (h₃ : σ₃.IsIrreducible ∧ σ₃.IsAdmissible) :
    HasExchangePresentation F D πAB w ν.val := by
  let v := lastPairStagesRealParameters (a := a) (b := b) (c := c) 0 r₂ r₃
  have hρ : ∀ i j, (ρ i j).IsIrreducible ∧ (ρ i j).IsAdmissible := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | exact h₃
  refine hasExchangePresentation_of_stages.{uF,uV} F D S πAB ρ v w ψ ν hρ ?_
  dsimp only [v]
  rw [lastPairStagesRealParameters_cast, Complex.ofReal_zero]
  let u := lastPairStagesParameters (a := a) (b := b) (c := c) 0 r₂ r₃
  let Y := innerBlocks T D S ρ u
  have hz : (![0, 0] : Fin 2 → ℂ) = 0 := by funext i; fin_cases i <;> rfl
  have E := firstPastPairCoarsePairFactors.{uF,uV} F σ₁ σ₂ σ₃ 0 r₂ r₃
  rw [hz] at E
  exact fun i => ((zeroTwistEquiv T («D» := D) πAB i).symm.trans
    (E i).symm).trans (zeroTwistEquiv T («D» := D) Y i)

open private eventually_exists_integral_on_slice eventually_exists_integral_family_on_slice
  firstFlatParameter_eq secondFlatParameter_eq firstFlatPermutation_eq secondFlatPermutation_eq
  coarseFlatPermutation_eq coarseFlatInversions from Langlands.Representation.Shahidi.CoarseSliceConvergence

local notation "z[" r "]" => (![(r : ℂ), 0] : Fin 2 → ℂ)
local notation "u[" r "]" => lastPairStagesParameters (a := a) (b := b) (c := c) r r₂ r₃

local notation "D₁" => twoBlockShape (a + 1 + b) c
local notation "S₁" => rightRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "Q₁" => BlockShape.flatten D₁ S₁
local notation "v₁" => firstPairSwapFamily a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w₁" => blockDiagonalPermutation D₁ S₁ v₁
set_option hygiene false in
set_option quotPrecheck false in
local notation "ρ₁" => firstPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "u₁[" r "]" => firstPairStagesParameters (a := a) (b := b) (c := c) r r₂ r₃
local notation "δ₁" => flattenedSmoothFamily F T D₁ S₁ ρ₁
local notation "z₁[" r "]" => flatParameter D₁ S₁ u₁[r]

local notation "D₂" => twoBlockShape b (a + 1 + c)
local notation "S₂" => leftRefinement b.succ a.succ c.succ
  (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c)
local notation "Q₂" => BlockShape.flatten D₂ S₂
local notation "v₂" => lastPairSwapFamily b.succ a.succ c.succ
  (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c)
local notation "w₂" => blockDiagonalPermutation D₂ S₂ v₂
set_option hygiene false in
set_option quotPrecheck false in
local notation "ρ₂" => lastPairStagesBlocks.{uF, uV} F T σ₂ σ₁ σ₃
local notation "u₂[" r "]" => lastPairStagesParameters (a := b) (b := a) (c := c) r₂ r r₃
local notation "δ₂" => flattenedSmoothFamily F T D₂ S₂ ρ₂
local notation "z₂[" r "]" => flatParameter D₂ S₂ u₂[r]

local notation "w₃" => firstPastPairFlatPermutation (a := a) (b := b) (c := c)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3000 in
/-- With the second and third exponents fixed, the literal coarse exchange
agrees with the two adjacent integrals for sufficiently large real first exponent. -/
theorem firstPastPairIntegralComparison_on_right_induced
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    [SigmaFinite ν.val.measure]
    (h₁ : Representation.IsIrreducible σ₁.representation ∧ σ₁.IsAdmissible)
    (h₂ : Representation.IsIrreducible σ₂.representation ∧ σ₂.IsAdmissible)
    (h₃ : Representation.IsIrreducible σ₃.representation ∧ σ₃.IsAdmissible) :
    ∃ R : ℝ, ∀ r : ℝ, R < r →
      FirstPastPairIntegralComparison.{uF, uV} F σ₁ σ₂ σ₃ r r₂ r₃ ν.val := by
  have hρ₁ : ∀ i j, Representation.IsIrreducible (ρ₁ i j).representation ∧
      (ρ₁ i j).IsAdmissible := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | exact h₃
  have hρ₂ : ∀ i j, Representation.IsIrreducible (ρ₂ i j).representation ∧
      (ρ₂ i j).IsAdmissible := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | exact h₃
  have hρ : ∀ i j, (ρ i j).IsAdmissible := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact h₁.2 | exact h₂.2 | exact h₃.2
  have hδ₁ : ∀ i, Representation.IsIrreducible (δ₁ i).representation ∧ (δ₁ i).IsAdmissible :=
    fun i =>
      let j := ((D₁).flattenBlockEquiv S₁).symm i
      hρ₁ j.1 j.2
  have hδ₂ : ∀ i, Representation.IsIrreducible (δ₂ i).representation ∧ (δ₂ i).IsAdmissible :=
    fun i =>
      let j := ((D₂).flattenBlockEquiv S₂).symm i
      hρ₂ j.1 j.2
  have hU := eventually_exists_integral_family_on_slice.{uF, uV} F D₁ S₁ ρ₁ hρ₁ v₁
    (fun r => u₁[r]) r₂ (by
      intro i r ij hij
      fin_cases i
      · change Fin 2 × Fin 2 at ij
        change ij ∈ permutationInversions 2 w at hij
        rw [permutationInversions_swap_adjacent (i := (0 : Fin 2)) (j := 1) rfl,
          Finset.mem_singleton] at hij
        subst ij
        change r - r₂ ≤ ((r : ℂ) - (r₂ : ℂ)).re
        simp only [Complex.sub_re, Complex.ofReal_re, le_refl]
      · change Fin 1 × Fin 1 at ij
        change ij ∈ permutationInversions 1 (1 : Equiv.Perm (Fin 1)) at hij
        simp [permutationInversions_one] at hij) ψ ν
  have hV := eventually_exists_integral_family_on_slice.{uF, uV} F D₂ S₂ ρ₂ hρ₂ v₂
    (fun r => u₂[r]) r₃ (by
      intro i r ij hij
      fin_cases i
      · change Fin 1 × Fin 1 at ij
        change ij ∈ permutationInversions 1 (1 : Equiv.Perm (Fin 1)) at hij
        simp [permutationInversions_one] at hij
      · change Fin 2 × Fin 2 at ij
        change ij ∈ permutationInversions 2 w at hij
        rw [permutationInversions_swap_adjacent (i := (0 : Fin 2)) (j := 1) rfl,
          Finset.mem_singleton] at hij
        subst ij
        change r - r₃ ≤ ((r : ℂ) - (r₃ : ℂ)).re
        simp only [Complex.sub_re, Complex.ofReal_re, le_refl]) ψ ν
  have hA₁ := eventually_exists_integral_on_slice.{uF, uV} F Q₁ δ₁ hδ₁ w₁
    (fun r => z₁[r]) r₂ (by
      intro r ij hij
      change Fin 3 × Fin 3 at ij
      change ij ∈ permutationInversions 3 w₁ at hij
      rw [firstFlatPermutation_eq (a := a) (b := b) (c := c),
        permutationInversions_swap_adjacent (i := (0 : Fin 3)) (j := 1) rfl,
        Finset.mem_singleton] at hij
      subst ij
      rw [firstFlatParameter_eq (a := a) (b := b) (c := c) r₂ r₃ r]
      simp) ψ ν
  have hA₂ := eventually_exists_integral_on_slice.{uF, uV} F Q₂ δ₂ hδ₂ w₂
    (fun r => z₂[r]) r₃ (by
      intro r ij hij
      change Fin 3 × Fin 3 at ij
      change ij ∈ permutationInversions 3 w₂ at hij
      rw [secondFlatPermutation_eq (a := a) (b := b) (c := c),
        permutationInversions_swap_adjacent (i := (1 : Fin 3)) (j := 2) rfl,
        Finset.mem_singleton] at hij
      subst ij
      rw [secondFlatParameter_eq (a := a) (b := b) (c := c) r₂ r₃ r]
      simp) ψ ν
  have hA₃ := eventually_exists_integral_on_slice.{uF, uV} F Q₁ δ₁ hδ₁ w₃
    (fun r => z₁[r]) (max r₂ r₃) (by
      intro r ij hij
      change Fin 3 × Fin 3 at ij
      change ij ∈ permutationInversions 3 w₃ at hij
      rw [coarseFlatPermutation_eq (a := a) (b := b) (c := c), coarseFlatInversions,
        Finset.mem_insert, Finset.mem_singleton] at hij
      rw [firstFlatParameter_eq (a := a) (b := b) (c := c) r₂ r₃ r]
      rcases hij with rfl | rfl
      · simpa using sub_le_sub_left (le_max_left r₂ r₃) r
      · simpa using sub_le_sub_left (le_max_right r₂ r₃) r) ψ ν
  obtain ⟨P, R, hP⟩ := firstPastPairPresentation.{uF,uV} F σ₁ σ₂ σ₃ r₂ r₃ ψ ν h₁ h₂ h₃
  have hM : ∀ᶠ r : ℝ in atTop, ∃ M : InducedMap T D πAB z[r] (permutedBlocks w πAB)
      (permutedParameter w z[r]), IsIntertwiningIntegral («T» := T) (B := D) ν.val.measure w πAB z[r] M := by
    filter_upwards [eventually_gt_atTop R] with r hr
    refine ⟨P.value z[r], (hP z[r] ?_).2⟩
    intro ij hij
    rw [permutationInversions_swap_adjacent (i := (0 : Fin 2)) (j := 1) rfl,
      Finset.mem_singleton] at hij
    subst ij
    simpa using hr
  have he : ∀ᶠ r : ℝ in atTop,
      FirstPastPairIntegralComparison.{uF, uV} F σ₁ σ₂ σ₃ r r₂ r₃ ν.val := by
    filter_upwards [hU, hV, hA₁, hA₂, hA₃, hM] with r hU hV hA₁ hA₂ hA₃ hM
    obtain ⟨U, hU⟩ := hU
    obtain ⟨V, hV⟩ := hV
    obtain ⟨A₁, hA₁⟩ := hA₁
    obtain ⟨A₂, hA₂⟩ := hA₂
    obtain ⟨A₃, hA₃⟩ := hA₃
    obtain ⟨M, hM⟩ := hM
    have hY (i : Fin 2) : (innerBlocks T D S ρ u[r] i).IsAdmissible :=
      induced_isAdmissible T (hρ i) (u[r] i)
    let v := lastPairStagesRealParameters (a := a) (b := b) (c := c) r r₂ r₃
    let hu := lastPairStagesRealParameters_cast (a := a) (b := b) (c := c) r r₂ r₃
    with_reducible_and_instances
      refine ⟨U, V, M, hU, hV, hM, ?_⟩
      intro f
      exact firstPastPairCoarsePairTarget_read_of_integrals.{uF, uV} F
        σ₁ σ₂ σ₃ r r₂ r₃ U V v hu ψ ν hY
        (fun i j => (hρ₁ i j).2) (fun i j => (hρ₂ i j).2) hδ₁
        hU hV A₁ A₂ A₃ hA₁ hA₂ hA₃ M hM f
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  exact ⟨R, fun r hr => hR r hr.le⟩

end Langlands.Shahidi
