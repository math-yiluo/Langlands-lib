import Langlands.Representation.Shahidi.CompactMeasures
import Langlands.Representation.RankinSelberg.LastRowCompactOrbitProof
import Langlands.Representation.Conductor.PrincipalCongruence
import Langlands.HarmonicAnalysis.GeneralScalarHaarScalingProof
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # The compact normalization tests

The compact block test of Shahidi (1984), p. 76, is open and contains
the identity. Its mass and the additive mass of the maximal ideal are
positive and finite. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.Shahidi

universe uF

section Open

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]

set_option maxHeartbeats 600000 in
/-- The four block conditions in the normalization test are open conditions. -/
theorem isOpen_compactNormalizationSet (O : Subring F) (n : ℕ) (I : Ideal O)
    (hO : IsOpen (O : Set F)) (hI : IsOpen (idealFieldSet O I)) :
    IsOpen (compactNormalizationSet O n I) := by
  let upperLeft : GeneralLinear (n + 1) F → Matrix (Fin n) (Fin n) F :=
    fun g i j => g.val i.castSucc j.castSucc
  let upperLeftChoices : Set (Matrix (Fin n) (Fin n) F) :=
    Units.val '' (GeneralLinearGroup.integralSubgroup (Fin n) O : Set (GeneralLinear n F))
  let centerChoices : Set F :=
    Units.val '' (RankinSelberg.integralUnits O : Set Fˣ)
  let S := upperLeft ⁻¹' upperLeftChoices ∩
    (⋂ i : Fin n, {g : GeneralLinear (n + 1) F | g.val i.castSucc (Fin.last n) ∈ O}) ∩
    (⋂ j : Fin n, {g : GeneralLinear (n + 1) F |
      g.val (Fin.last n) j.castSucc ∈ idealFieldSet O I}) ∩
    {g : GeneralLinear (n + 1) F | g.val (Fin.last n) (Fin.last n) ∈ centerChoices}
  have hS : compactNormalizationSet O n I = S := by
    ext g
    simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq,
      compactNormalizationSet, upperLeftChoices, centerChoices, Set.mem_image]
    constructor
    · rintro ⟨⟨k, hk, hkl⟩, hy, hx, a, ha, hal⟩
      exact ⟨⟨⟨⟨k, hk, funext fun i => funext fun j => (hkl i j).symm⟩, hy⟩, hx⟩, a, ha,
        hal.symm⟩
    · rintro ⟨⟨⟨⟨k, hk, hkl⟩, hy⟩, hx⟩, a, ha, hal⟩
      exact ⟨⟨k, hk, fun i j => congr_fun (congr_fun hkl.symm i) j⟩, hy, hx, a, ha, hal.symm⟩
  have hUpper : IsOpen upperLeftChoices :=
    (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isOpenMap
      _ (GeneralLinearGroup.isOpen_integralSubgroup (Fin n) O hO)
  have hCenter : IsOpen centerChoices :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).isOpenMap _
      (RankinSelberg.integralUnits_isOpen O hO)
  have hcont (i j : Fin (n + 1)) : Continuous (fun g : GeneralLinear (n + 1) F => g.val i j) := by
    have hentry : Continuous (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) F => X i j) :=
      continuous_apply_apply i j
    exact hentry.comp Units.continuous_val
  have hleft : Continuous upperLeft :=
    continuous_pi fun i => continuous_pi fun j => hcont i.castSucc j.castSucc
  rw [hS]
  apply IsOpen.inter
  · apply IsOpen.inter
    · apply IsOpen.inter
      · exact hUpper.preimage hleft
      · apply isOpen_iInter_of_finite
        intro i
        exact hO.preimage (hcont i.castSucc (Fin.last n))
    · apply isOpen_iInter_of_finite
      intro j
      exact hI.preimage (hcont (Fin.last n) j.castSucc)
  · exact hCenter.preimage (hcont (Fin.last n) (Fin.last n))

end Open

section LocalField

variable {F : Type uF} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [T2Space F]

local notation "𝒪[" F "]" => Valuation.integer (ValuativeRel.valuation F)

/-- The maximal ideal to a fixed power is open as a subset of the field. -/
theorem isOpen_idealFieldSet_maximalIdeal_pow (r : ℕ) :
    IsOpen (idealFieldSet 𝒪[F] (IsLocalRing.maximalIdeal 𝒪[F] ^ r)) :=
  (HarmonicAnalysis.GeneralLocalField.isOpen_integer F).isOpenEmbedding_subtypeVal.isOpenMap
    _ (IsLocalRing.isOpen_maximalIdeal_pow 𝒪[F] r)

/-- Each positive finite normalization of Haar measure has positive finite
mass on the ideal box in one field coordinate. -/
theorem idealFieldSet_maximalIdeal_pow_measure_pos_lt_top
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure] (r : ℕ) :
    let S := idealFieldSet 𝒪[F] (IsLocalRing.maximalIdeal 𝒪[F] ^ r)
    0 < μ S ∧ μ S < ⊤ := by
  intro S
  exact ⟨(isOpen_idealFieldSet_maximalIdeal_pow (F := F) r).measure_pos μ
    ⟨0, zero_mem_idealFieldSet _ _⟩,
    (measure_mono (show S ⊆ (𝒪[F] : Set F) from fun _ ⟨x, _, h⟩ => h ▸ x.property)).trans_lt
      (HarmonicAnalysis.GeneralLocalField.isCompact_integer F).measure_lt_top⟩

/-- The compact normalization test in the actual integral subgroup has
positive finite mass for any Haar measure of that subgroup. -/
theorem compactNormalizationTest_measure_pos_lt_top (n r : ℕ)
    [MeasurableSpace (GeneralLinearGroup.integralSubgroup (Fin (n + 1)) 𝒪[F])]
    [BorelSpace (GeneralLinearGroup.integralSubgroup (Fin (n + 1)) 𝒪[F])]
    (dk : Measure (GeneralLinearGroup.integralSubgroup (Fin (n + 1)) 𝒪[F])) [dk.IsHaarMeasure] :
    let S := compactNormalizationTest 𝒪[F] n (IsLocalRing.maximalIdeal 𝒪[F] ^ r)
    0 < dk S ∧ dk S < ⊤ := by
  intro S
  have hS : IsOpen S := (isOpen_compactNormalizationSet _ _ _
    (HarmonicAnalysis.GeneralLocalField.isOpen_integer F)
    (isOpen_idealFieldSet_maximalIdeal_pow (F := F) r)).preimage continuous_subtype_val
  have : CompactSpace (GeneralLinearGroup.integralSubgroup (Fin (n + 1)) 𝒪[F]) :=
    isCompact_iff_compactSpace.mp (GeneralLinearGroup.isCompact_integralSubgroup _ _
      (HarmonicAnalysis.GeneralLocalField.isCompact_integer F))
  exact ⟨hS.measure_pos dk ⟨1, one_mem_compactNormalizationTest _ _ _⟩,
    (measure_mono (Set.subset_univ S)).trans_lt isCompact_univ.measure_lt_top⟩

end LocalField

end Langlands.Shahidi
