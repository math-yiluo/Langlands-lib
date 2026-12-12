import Langlands.Representation.Shahidi.EqualRankMatrixCutoffs
import Langlands.Representation.RankinSelberg.LastRowCompactOrbitProof
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonPrincipalAverage

/-! # Right Fourier averaging on cofinal matrix lattices -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet HarmonicAnalysis MeasureTheory RankinSelberg

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear (n + 1) F.Carrier) :=
  borel _
private local instance glBorel (n : ℕ) : BorelSpace (GeneralLinear (n + 1) F.Carrier) := ⟨rfl⟩

local notation "G" => GeneralLinear (n + 1) F.Carrier

/-- In the invertible coordinate the positive Jacquet character reads the
first entry of the last row. -/
def equalRankCornerPhase (ψ : UnitaryAdditiveCharacter F.Carrier) (g : G) : ℂ :=
  ψ.complex (lastRow g 0)

private theorem continuous_equalRankCornerPhase (ψ : UnitaryAdditiveCharacter F.Carrier) :
    Continuous (equalRankCornerPhase F n ψ) :=
  ψ.continuous_complex.comp ((continuous_apply _).comp continuous_lastRow)

set_option maxHeartbeats 2300000 in
/-- Once a right average of the corner character is expressed as a compact
last-row cutoff, it evaluates all sufficiently large lattice truncations of
the coefficient. The multiplicative Haar measure is unchanged. -/
theorem equalRankCornerPhase_integral_of_rowAverage
    (η : Measure G) [SFinite η] [η.IsMulRightInvariant]
    (ψ : UnitaryAdditiveCharacter F.Carrier) (Ω : Set G)
    (hΩm : MeasurableSet Ω) (hΩfin : η Ω ≠ ⊤) (hΩpos : η Ω ≠ 0)
    (hΩ : Ω ⊆ GeneralLinearGroup.integralSubgroup (Fin (n + 1)) (T).Integers)
    (a : G → ℂ) (ha : ∀ k ∈ Ω, ∀ g, a (g * k) = a g)
    (C : Set G) (hC : IsCompact C) (hS : Function.support a ⊆ scalarSaturation C)
    (Φ : SchwartzBruhat (Fin (n + 1) → F.Carrier))
    (havg : ∀ g, normalizedRightAverage η Ω (equalRankCornerPhase F n ψ) g = Φ (lastRow g))
    (hI : ∀ d : ℤ, IntegrableOn a {g : G | g.val ∈ jacquetMatrixLattice F (n + 1) (n + 1) d} η) :
    ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d →
      Integrable (fun g : G => a g * Φ (lastRow g)) η ∧
      (∫ g in {g : G | g.val ∈ jacquetMatrixLattice F (n + 1) (n + 1) d},
        a g * equalRankCornerPhase F n ψ g ∂η) = ∫ g : G, a g * Φ (lastRow g) ∂η := by
  let H := equalRankCornerPhase F n ψ
  let := (T).generalLinearTopologicalGroup (n + 1)
  let := (T).generalLinearSecondCountableTopology (n + 1)
  obtain ⟨d₀, hd₀⟩ := exists_jacquetMatrixLattice_of_lastRow F C hC
    (tsupport (Φ : (Fin (n + 1) → F.Carrier) → ℂ)) Φ.hasCompactSupport
  refine ⟨d₀, fun d hd => ?_⟩
  let L := jacquetMatrixLattice F (n + 1) (n + 1) d
  let S := {g : G | g.val ∈ L}
  let b := S.indicator a
  have hSm : MeasurableSet S := (L.isOpen.preimage Units.continuous_val).measurableSet
  have hb (k : G) (hk : k ∈ Ω) (g : G) : b (g * k) = b g := by
    dsimp only [b]
    have hmem : g * k ∈ S ↔ g ∈ S :=
      jacquetMatrixLattice_mul_iff F k (hΩ hk) g.val
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hmem.mpr hg), ha k hk]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (fun hz => hg (hmem.mp hz))]
  have hbi : Integrable b η := (integrable_indicator_iff hSm).2 (hI d)
  have hba : Integrable (fun g : G => b g * H g) η := by
    apply hbi.mul_bdd (continuous_equalRankCornerPhase F n ψ).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun g => (ψ.norm_complex (lastRow g 0)).le
  obtain ⟨hif, hEq⟩ := normalizedRightAverage_integral η Ω hΩm hΩfin hΩpos b H hb hba
  have he : (fun g : G => b g * normalizedRightAverage η Ω H g) =
      fun g => a g * Φ (lastRow g) := by
    funext g
    dsimp only [b]
    rw [havg]
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem hg, zero_mul]
      by_contra hn
      have h₁ : a g ≠ 0 := left_ne_zero_of_mul (Ne.symm hn)
      have h₂ : Φ (lastRow g) ≠ 0 := right_ne_zero_of_mul (Ne.symm hn)
      exact hg (jacquetMatrixLattice_mono F _ _ hd
        (hd₀ g (hS h₁) (subset_tsupport _ h₂)))
  rw [he] at hif hEq
  have he' : (fun g : G => b g * H g) = S.indicator (fun g : G => a g * H g) := by
    funext g
    dsimp only [b]
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]
  rw [he', integral_indicator hSm] at hEq
  exact ⟨hif, hEq.symm⟩

end Langlands.Shahidi
