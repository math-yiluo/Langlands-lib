import Langlands.Representation.Shahidi.EqualRankFourierSmoothing
import Langlands.Representation.Shahidi.EqualRankExchangeMeasure
import Langlands.Representation.RankinSelberg.UniformRankOneTwistEpsilon
import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-! # The row Fourier average of a principal congruence subgroup -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg RankinSelberg.UniformTwist
  RankinSelberg.UniformRankOneTwist
open scoped NNReal

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear (n + 1) F.Carrier) :=
  borel _
private local instance glBorel (n : ℕ) : BorelSpace (GeneralLinear (n + 1) F.Carrier) := ⟨rfl⟩

local notation "r" => n + 1
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier
local notation "Row" => Fin (n + 1) → F.Carrier
local notation "K[" j "]" => Conductor.principalLevelSubgroup F.Carrier n j

theorem equalRankPrincipalLevel_le_integral (j : ℕ) :
    K[j] ≤ GeneralLinearGroup.integralSubgroup (Fin r) (T).Integers := by
  intro g hg
  have hg₀ := Conductor.principalLevelSubgroup_antitone F.Carrier n (Nat.zero_le j) hg
  rw [Conductor.principalLevelSubgroup_zero] at hg₀
  exact (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
    ((Conductor.mem_integralSubgroup _ _ _).mp hg₀)

set_option maxHeartbeats 1500000 in
/-- On a positive principal congruence subgroup, the invertible-coordinate
Haar measure agrees with additive matrix measure in entry coordinates. -/
theorem equalRankPrincipalLevel_integral (ν : AdditiveHaarMeasure F.Carrier)
    {j : ℕ} (hj : 0 < j) (W : Mat → ℂ) :
    (∫ g in (K[j] : Set G), W g.val ∂equalRankExchangeHaar F n (rectangularMeasure ν r r)) =
      ∫ X, (principalSet F n j).indicator W X ∂rectangularMeasure ν r r := by
  let μ := rectangularMeasure ν r r
  let η := equalRankExchangeHaar F n μ
  let f := (principalSet F n j).indicator W
  let Ω := (K[j] : Set G)
  have hΩm : MeasurableSet Ω := (Conductor.principalLevelOpenSubgroup F.Carrier n j).isOpen.measurableSet
  have hf (X : Mat) (hX : X ∉ Set.range (Units.val : G → Mat)) : f X = 0 := by
    apply Set.indicator_of_notMem
    intro hx
    have hX' : ∀ i l, X i l - (1 : Mat) i l ∈ UnequalRankMirabolicUnitTest.levelSet F.Carrier j := by
      intro i l
      rw [RankOneBox.levelSet_eq_additiveLattice F j]
      exact hx i l
    obtain ⟨g, _, hval⟩ := UnequalRankMirabolicUnitTest.exists_mem_principalLevelSubgroup hj X hX'
    exact hX ⟨g, hval⟩
  have hval (g : G) : equalRankDeterminantDensity F n g • f g.val =
      Ω.indicator (fun x : G => W x.val) g := by
    change equalRankDeterminantDensity F n g • (principalSet F n j).indicator W g.val = _
    by_cases hg : g ∈ Ω
    · have h₁ := (val_mem_principalSet_iff F hj g).mpr hg
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem h₁]
      have hnorm := NormalizedIntertwining.determinantNorm_eq_one_of_mem_integralSubgroup g
        (equalRankPrincipalLevel_le_integral F n j hg)
      have hd : equalRankDeterminantDensity F n g = 1 := by
        change ((T).determinantNorm r g : ℝ≥0) ^ r = 1
        rw [hnorm, Units.val_one, one_pow]
      rw [hd, one_smul]
    · rw [Set.indicator_of_notMem hg,
        Set.indicator_of_notMem (fun hz => hg ((val_mem_principalSet_iff F hj g).mp hz)), smul_zero]
  have he := (equalRank_integral_invertedCoordinate F n μ f hf).2
  change (∫ X, f X ∂μ) =
    ∫ g : G, equalRankDeterminantDensity F n g⁻¹ • f (g⁻¹).val ∂η at he
  let : η.IsInvInvariant := equalRankExchangeHaar_isInvInvariant F n μ
  simp_rw [hval] at he
  rw [integral_inv_eq_self, integral_indicator hΩm] at he
  exact he.symm

private def cornerFourierProbe (g : G) : Mat :=
  fun i j => if j = 0 then lastRow g i else 0

private theorem rectangularPairing_cornerFourierProbe (g : G) (X : Mat) :
    rectangularPairing X (cornerFourierProbe F n g) = (g.val * X) (Fin.last n) 0 := by
  classical
  simp [rectangularPairing, cornerFourierProbe, lastRow, Matrix.mul_apply, mul_ite, mul_comm]

/-- The phase and support of the normalized principal average, on the last row. -/
def equalRankRowPhaseCutoff (ψ : UnitaryAdditiveCharacter F.Carrier) (j : ℕ) :
    SchwartzBruhat Row := by
  let S : Set Row := Set.univ.pi fun _ => ((T).additiveLattice ((T).additiveConductor ψ + j) : Set F.Carrier)
  have hSc : IsCompact S := isCompact_univ_pi fun _ => (T).isCompact_additiveLattice _
  have hSo : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ => (T).isOpen_additiveLattice _
  let a := fun y : Row => ψ.complex (y 0)
  have ha : IsLocallyConstant a :=
    (isLocallyConstant_of_continuous_addChar ψ.complex ψ.continuous_complex).comp_continuous
      (continuous_apply 0)
  exact ⟨S.indicator a, (LocallyConstant.indicator ⟨a, ha⟩ ⟨hSc.isClosed, hSo⟩).isLocallyConstant,
    HasCompactSupport.intro hSc fun _ hz => Set.indicator_of_notMem hz a⟩

set_option maxHeartbeats 1700000 in
private theorem equalRankPrincipalLevel_fourierIntegral
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)
    {j : ℕ} (hj : 0 < j) (Y : Mat) :
    (∫ g in (K[j] : Set G), ψ.complex (rectangularPairing g.val Y)
        ∂equalRankExchangeHaar F n (rectangularMeasure ν r r)) =
      rectangularFourierIntegral ψ ν (rectangularLatticeCosetTest F T (fun _ _ => -(j : ℤ)) 1) Y := by
  rw [equalRankPrincipalLevel_integral F n ν hj (fun X => ψ.complex (rectangularPairing X Y))]
  unfold rectangularFourierIntegral
  apply integral_congr_ae
  filter_upwards [] with X
  change (principalSet F n j).indicator (fun X => ψ.complex (rectangularPairing X Y)) X =
    rectangularLatticeCosetTest F T (fun _ _ => -(j : ℤ)) 1 X * ψ.complex (rectangularPairing X Y)
  rw [rectangularLatticeCosetTest_apply, ← principalSet_eq_coset]
  by_cases hX : X ∈ principalSet F n j
  · rw [Set.indicator_of_mem hX, Set.indicator_of_mem hX, one_mul]
  · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX, zero_mul]

set_option maxHeartbeats 1800000 in
theorem equalRankPrincipalLevel_measureReal
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier) {j : ℕ} (hj : 0 < j) :
    ((equalRankExchangeHaar F n (rectangularMeasure ν r r)).real (K[j] : Set G) : ℂ) =
      rectangularLatticeVolume F T ν (fun _ _ : Fin r => -(j : ℤ)) := by
  have h0 : ∀ X : Mat, rectangularPairing X (0 : Mat) = 0 := by
    intro X
    simp [rectangularPairing]
  have hx := equalRankPrincipalLevel_fourierIntegral F n ψ ν hj (0 : Mat)
  simp only [h0, AddChar.map_zero_eq_one, integral_const, Complex.real_smul, mul_one] at hx
  simp only [measureReal_def, Measure.restrict_apply_univ] at hx
  rw [measureReal_def, hx, rectangularLatticeCoset_fourierIntegral]
  have hz : (0 : Mat) ∈ rectangularLatticeCoset F T
      (fun _ _ => (T).additiveConductor ψ - (-(j : ℤ))) 0 := by
    apply (mem_rectangularLatticeCoset F T _ _ _).mpr
    intro i l
    simpa only [Matrix.zero_apply, sub_self] using ((T).additiveLattice _).zero_mem
  rw [Set.indicator_of_mem hz, h0, AddChar.map_zero_eq_one, mul_one, mul_one]

set_option maxHeartbeats 2600000 in
/-- The normalized principal average of the corner phase is exactly
the row phase supported on the dual box. -/
theorem equalRankPrincipalAverage_row
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)
    {j : ℕ} (hj : 0 < j) (g : G) :
    normalizedRightAverage (equalRankExchangeHaar F n (rectangularMeasure ν r r))
      (K[j] : Set G) (equalRankCornerPhase F n ψ) g =
        equalRankRowPhaseCutoff F n ψ j (lastRow g) := by
  let Y := cornerFourierProbe F n g
  let c := rectangularLatticeVolume F T ν (fun _ _ : Fin r => -(j : ℤ))
  have hc : c ≠ 0 := by
    unfold c rectangularLatticeVolume
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro l _
    exact Complex.ofReal_ne_zero.mpr ((padicLatticeHaar F T).1 ν _).2.1.ne'
  have hE := equalRankPrincipalLevel_fourierIntegral F n ψ ν hj Y
  rw [normalizedRightAverage, equalRankPrincipalLevel_measureReal F n ψ ν hj]
  change c⁻¹ * (∫ k in (K[j] : Set G), ψ.complex ((g.val * k.val) (Fin.last n) 0)
      ∂equalRankExchangeHaar F n (rectangularMeasure ν r r)) = _
  simp_rw [← rectangularPairing_cornerFourierProbe F n g]
  rw [hE, rectangularLatticeCoset_fourierIntegral]
  let S : Set Row := Set.univ.pi fun _ =>
    ((T).additiveLattice ((T).additiveConductor ψ + j) : Set F.Carrier)
  have hmem : Y ∈ rectangularLatticeCoset F T (fun _ _ => (T).additiveConductor ψ - (-(j : ℤ))) 0 ↔
      lastRow g ∈ S := by
    rw [mem_rectangularLatticeCoset]
    change (∀ i l, Y i l - 0 ∈ (T).additiveLattice ((T).additiveConductor ψ - (-(j : ℤ)))) ↔
      (∀ i ∈ Set.univ, lastRow g i ∈ ((T).additiveLattice ((T).additiveConductor ψ + j) : Set F.Carrier))
    simp only [sub_zero, sub_neg_eq_add, Set.mem_univ, forall_const]
    constructor
    · intro h i
      have he : Y i 0 = lastRow g i := ite_eq_left rfl
      have hi := h i 0
      rw [he] at hi
      exact hi
    · intro h i l
      by_cases hl : l = 0
      · have he : Y i l = lastRow g i := ite_eq_left hl
        rw [he]
        exact h i
      · have he : Y i l = 0 := ite_eq_right hl
        rw [he]
        exact ((T).additiveLattice _).zero_mem
  have hpair : rectangularPairing (1 : Mat) Y = lastRow g 0 := by
    rw [rectangularPairing_cornerFourierProbe F n g, Matrix.mul_one]
    rfl
  rw [hpair]
  change c⁻¹ * (c * ψ.complex (lastRow g 0) * _) =
    S.indicator (fun y => ψ.complex (y 0)) (lastRow g)
  by_cases hg : lastRow g ∈ S
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hmem.mpr hg), mul_one,
      ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (fun hz => hg (hmem.mp hz)),
      mul_zero, mul_zero]

end Langlands.Shahidi
