import Langlands.Representation.Shahidi.EqualRankPrincipalFourier

/-! # The row Fourier integral on an invariant truncation -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet HarmonicAnalysis MeasureTheory RankinSelberg
  RankinSelberg.GLDeterminantDensity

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
local notation "K[" j "]" => Conductor.principalLevelSubgroup F.Carrier n j

/-- Invertible matrices with entries in a radical truncation. -/
def equalRankTruncatedGroup (L : Set Mat) : Set G := (Units.val : G → Mat) ⁻¹' L

set_option maxHeartbeats 3200000 in
/-- The principal row cutoff computes the exchange Fourier integral on any
sufficiently large compact open truncation preserved by the principal subgroup. -/
theorem equalRankCornerPhase_integral_on_truncation
    (ν : AdditiveHaarMeasure F.Carrier) (ψ : UnitaryAdditiveCharacter F.Carrier)
    {j : ℕ} (hj : 0 < j) (a : G → ℂ) (ha : ∀ k ∈ K[j], ∀ g, a (g * k) = a g)
    (C : Set G) (hC : IsCompact C) (hS : Function.support a ⊆ scalarSaturation C) :
    let η := equalRankExchangeHaar F n (rectangularMeasure ν r r)
    ∃ B : OpenAddSubgroup Mat, IsCompact (B : Set Mat) ∧
      ∀ L : OpenAddSubgroup Mat, IsCompact (L : Set Mat) → B ≤ L →
        (∀ k ∈ K[j], ∀ X : Mat, X * k.val ∈ L ↔ X ∈ L) →
        IntegrableOn a (equalRankTruncatedGroup F n L) η →
        Integrable (fun g : G => a g * equalRankRowPhaseCutoff F n ψ j (lastRow g)) η ∧
          (∫ g in equalRankTruncatedGroup F n L, a g * equalRankCornerPhase F n ψ g ∂η) =
            ∫ g : G, a g * equalRankRowPhaseCutoff F n ψ j (lastRow g) ∂η := by
  let η := equalRankExchangeHaar F n (rectangularMeasure ν r r)
  let Φ := equalRankRowPhaseCutoff F n ψ j
  obtain ⟨d₀, hd₀⟩ := exists_jacquetMatrixLattice_of_lastRow F C hC
    (tsupport (Φ : (Fin r → F.Carrier) → ℂ)) Φ.hasCompactSupport
  refine ⟨jacquetMatrixLattice F r r d₀, jacquetMatrixLattice_isCompact F r r d₀,
    fun L hL hBL hK hI => ?_⟩
  let := (T).generalLinearTopologicalGroup r
  let := (T).generalLinearSecondCountableTopology r
  let := (T).generalLinearLocallyCompactSpace r
  let : MeasurableAdd₂ F.Carrier := ⟨continuous_add.measurable⟩
  obtain ⟨c, hc, hη⟩ := padic_exists_weightedRestriction_eq_generalLinearHaar F T n
    (rectangularMeasure ν r r)
  change η = c • generalLinearHaar F.Carrier n at hη
  have : SFinite η := by
    rw [hη]
    infer_instance
  have : η.IsMulRightInvariant := by
    rw [hη]
    infer_instance
  let Ω := (K[j] : Set G)
  have hΩo : IsOpen Ω := (Conductor.principalLevelOpenSubgroup F.Carrier n j).isOpen
  have hΩc : IsCompact Ω := Conductor.isCompact_principalLevelOpenSubgroup F.Carrier n j
  have hΩfin : η Ω ≠ ⊤ := by
    rw [hη, Measure.smul_apply]
    change (↑c : ENNReal) * generalLinearHaar F.Carrier n Ω ≠ ⊤
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (hΩc.measure_lt_top (μ := generalLinearHaar F.Carrier n)).ne
  have hΩpos : η Ω ≠ 0 := by
    rw [hη, Measure.smul_apply]
    change (↑c : ENNReal) * generalLinearHaar F.Carrier n Ω ≠ 0
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr hc.ne')
      (hΩo.measure_pos (generalLinearHaar F.Carrier n)
        ⟨1, (K[j]).one_mem⟩).ne'
  let S := equalRankTruncatedGroup F n L
  have hSm : MeasurableSet S := (L.isOpen.preimage Units.continuous_val).measurableSet
  let b := S.indicator a
  have hb (k : G) (hk : k ∈ Ω) (g : G) : b (g * k) = b g := by
    have hmem : g * k ∈ S ↔ g ∈ S := hK k hk g.val
    by_cases hg : g ∈ S
    · simp only [b, Set.indicator_of_mem hg, Set.indicator_of_mem (hmem.mpr hg), ha k hk]
    · simp only [b, Set.indicator_of_notMem hg, Set.indicator_of_notMem (fun hz => hg (hmem.mp hz))]
  have hbS : Function.support b ⊆ scalarSaturation C := by
    intro g hg
    apply hS
    intro hn
    exact hg (Set.indicator_apply_eq_zero.mpr fun _ => hn)
  have hbI : Integrable b η := (integrable_indicator_iff hSm).2 hI
  obtain ⟨d₁, hd₁⟩ := equalRankCornerPhase_integral_of_rowAverage F n η ψ Ω
    hΩo.measurableSet hΩfin hΩpos (equalRankPrincipalLevel_le_integral F n j) b hb C hC hbS Φ
    (equalRankPrincipalAverage_row F n ψ ν hj) (fun _ => hbI.integrableOn)
  obtain ⟨d₂, hd₂⟩ := exists_le_jacquetMatrixLattice F hL
  let d := max d₁ d₂
  obtain ⟨hif, he⟩ := hd₁ d (le_max_left _ _)
  have heΦ : (fun g => b g * Φ (lastRow g)) = fun g => a g * Φ (lastRow g) := by
    funext g
    dsimp only [b]
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem hg, zero_mul]
      by_contra hn
      have h₁ : a g ≠ 0 := left_ne_zero_of_mul (Ne.symm hn)
      have h₂ : Φ (lastRow g) ≠ 0 := right_ne_zero_of_mul (Ne.symm hn)
      exact hg (hBL (hd₀ g (hS h₁) (subset_tsupport _ h₂)))
  rw [heΦ] at hif he
  refine ⟨hif, ?_⟩
  calc
    _ = ∫ g, b g * equalRankCornerPhase F n ψ g ∂η := by
      rw [← integral_indicator hSm]
      apply integral_congr_ae
      filter_upwards [] with g
      by_cases hg : g ∈ S
      · simp only [b, Set.indicator_of_mem hg]
      · simp only [b, Set.indicator_of_notMem hg, zero_mul]
    _ = _ := by
      rw [← he]
      symm
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [] with g hg
      have hng : g ∉ S := fun hgs =>
        hg (jacquetMatrixLattice_mono F r r (le_max_right d₁ d₂) (hd₂ hgs))
      simp only [b, Set.indicator_of_notMem hng, zero_mul]

end Langlands.Shahidi
