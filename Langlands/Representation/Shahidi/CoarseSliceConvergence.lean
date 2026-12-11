import Langlands.Representation.Shahidi.CoarseSliceScalar
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof

/-! # Convergence of the coarse and adjacent exchanges on a real slice -/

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

private theorem eventually_exists_integral_on_slice {N : ℕ} (B : BlockShape N)
    (π : Blocks.{uF, max uF uV} T B)
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (w : Equiv.Perm (Fin B.length)) (z : ℝ → Fin B.length → ℂ) (d : ℝ)
    (hz : ∀ r ij, ij ∈ permutationInversions B.length w →
      r - d ≤ (z r ij.1 - z r ij.2).re)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ) :
    ∀ᶠ r in atTop, ∃ M : InducedMap T B π (z r) (permutedBlocks (B := B) w π)
        (permutedParameter (B := B) w (z r)),
      IsIntertwiningIntegral («T» := T) (B := B) ν.val.measure w π (z r) M := by
  obtain ⟨P, R, hP⟩ :=
    unnormalizedPresentationExistence_proof.{uF, uV} p F ψ ν N B π hπ w
  filter_upwards [eventually_gt_atTop (R + d)] with r hr
  exact ⟨P.value (z r), (hP (z r) fun ij hij =>
    (lt_sub_iff_add_lt.mpr hr).trans_le (hz r ij hij)).2⟩

private theorem eventually_exists_integral_family_on_slice {N : ℕ}
    (B : BlockShape N) (S : BlockRefinement B)
    (π : ∀ i, Blocks.{uF, max uF uV} T (S i))
    (hπ : ∀ i j, Representation.IsIrreducible (π i j).representation ∧ (π i j).IsAdmissible)
    (w : ∀ i, Equiv.Perm (Fin (S i).length)) (z : ℝ → ∀ i, Fin (S i).length → ℂ) (d : ℝ)
    (hz : ∀ i r ij, ij ∈ permutationInversions (S i).length (w i) →
      r - d ≤ (z r i ij.1 - z r i ij.2).re)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ) :
    ∀ᶠ r in atTop,
      ∃ M : ∀ i, InducedMap T (S i) (π i) (z r i) (permutedBlocks (B := S i) (w i) (π i))
          (permutedParameter (B := S i) (w i) (z r i)),
        ∀ i, IsIntertwiningIntegral («T» := T) (B := S i) ν.val.measure (w i) (π i) (z r i) (M i) := by
  classical
  have h := eventually_all.2 fun i =>
    eventually_exists_integral_on_slice.{uF, uV} F (S i) (π i) (hπ i) (w i) (fun r => z r i)
      d (hz i) ψ ν
  filter_upwards [h] with r hr
  exact ⟨fun i => (hr i).choose, fun i => (hr i).choose_spec⟩

variable {a b c : ℕ}

local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)

/-- Real inner exponents for the singleton followed by the last pair. -/
def lastPairStagesRealParameters (r₁ r₂ r₃ : ℝ) : ∀ i, Fin (S i).length → ℝ :=
  Fin.cases (motive := fun i : Fin 2 => Fin (S i).length → ℝ)
    (fun _ => r₁) (Fin.cases ![r₂, r₃] finZeroElim)

theorem lastPairStagesRealParameters_cast (r₁ r₂ r₃ : ℝ) :
    (fun i j => (lastPairStagesRealParameters (a := a) (b := b) (c := c) r₁ r₂ r₃ i j : ℂ)) =
      lastPairStagesParameters (a := a) (b := b) (c := c) r₁ r₂ r₃ := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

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
local notation "z[" r "]" => (![(r : ℂ), 0] : Fin 2 → ℂ)

set_option hygiene false in
set_option quotPrecheck false in
local notation "ρ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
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

private theorem firstFlatParameter_eq (r : ℝ) :
    z₁[r] = (![r, r₂, r₃] : Fin 3 → ℂ) := by
  funext i
  fin_cases i <;> rfl

private theorem secondFlatParameter_eq (r : ℝ) :
    z₂[r] = (![r₂, r, r₃] : Fin 3 → ℂ) := by
  funext i
  fin_cases i <;> rfl

private theorem firstFlatPermutation_eq :
    @Eq (Equiv.Perm (Fin 3)) w₁ (Equiv.swap 0 1) :=
  blockDiagonalPermutation_firstPair a.succ b.succ c.succ
    (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)

private theorem secondFlatPermutation_eq :
    @Eq (Equiv.Perm (Fin 3)) w₂ (Equiv.swap 1 2) :=
  blockDiagonalPermutation_lastPair b.succ a.succ c.succ
    (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c)

private theorem coarseFlatPermutation_eq :
    @Eq (Equiv.Perm (Fin 3)) w₃ (Equiv.swap 1 2 * Equiv.swap 0 1) :=
  congrArg (fun m : Equiv.Perm (Fin 3) => Equiv.swap 1 2 * m)
    (firstFlatPermutation_eq (a := a) (b := b) (c := c))

private theorem coarseFlatInversions :
    permutationInversions 3 (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) =
      {((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3))} := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3000 in
/-- With the second and third exponents fixed, the literal coarse exchange
agrees with the two adjacent integrals for sufficiently large real first exponent. -/
theorem firstPastPairIntegralComparison_on_right
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    [SigmaFinite ν.val.measure]
    (h₁ : Representation.IsIrreducible σ₁.representation ∧ σ₁.IsAdmissible)
    (h₂ : Representation.IsIrreducible σ₂.representation ∧ σ₂.IsAdmissible)
    (h₃ : Representation.IsIrreducible σ₃.representation ∧ σ₃.IsAdmissible)
    (hBC : Representation.IsIrreducible (BC).representation ∧ (BC).IsAdmissible) :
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
  have hπAB : ∀ i, Representation.IsIrreducible (πAB i).representation ∧ (πAB i).IsAdmissible := by
    intro i
    fin_cases i
    · exact h₁
    · exact hBC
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
  have hM := eventually_exists_integral_on_slice.{uF, uV} F D πAB hπAB w
    (fun r => z[r]) 0 (by
      intro r ij hij
      rw [permutationInversions_swap_adjacent (i := (0 : Fin 2)) (j := 1) rfl,
        Finset.mem_singleton] at hij
      subst ij
      simp) ψ ν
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
