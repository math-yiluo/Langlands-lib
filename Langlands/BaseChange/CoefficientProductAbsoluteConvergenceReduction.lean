import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.BaseChange.SquareIntegrableCharacterDiscriminantBoundStatement
import Langlands.BaseChange.SquareIntegrableCoefficientDiscriminantIntegrabilityStatement
import Langlands.BaseChange.SquareIntegrableCoefficientProductAbsoluteConvergenceStatement

/-! # Absolute convergence of the character–coefficient product from two estimates -/

namespace Langlands.BaseChange

open MeasureTheory Langlands.JacquetLanglands

/-- The discriminant bound for the character and the discriminant-weighted integrability of
the coefficient give absolute convergence of the descended character–coefficient product. -/
def SquareIntegrableCoefficientProductAbsoluteConvergenceReductionStatement.{u, uV, uW} :
    Prop :=
  SquareIntegrableCharacterDiscriminantBoundStatement.{u, uV} →
    SquareIntegrableCoefficientDiscriminantIntegrabilityStatement.{u, uW} →
      SquareIntegrableCoefficientProductAbsoluteConvergenceStatement.{u, uV, uW}

universe u uV uW

theorem squareIntegrableCoefficientProductAbsoluteConvergenceReduction :
    SquareIntegrableCoefficientProductAbsoluteConvergenceReductionStatement.{u, uV, uW} := by
  intro hbound hint F _ _ _ _ _ n hn _ _ μ _ V _ _ ρ W _ _ π hρ hπ hirρ _ cρ cπ hc Θ _ hval v ℓ
  classical
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) :=
    centralQuotientMeasurableSpace F n
  have : BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) :=
    centralQuotientBorelSpace F n
  let μG : Measure (GeneralLinear n F) := Measure.haar
  have : μG.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  obtain ⟨C, hC⟩ := hbound F n ρ hρ hirρ
  have hI := hint F n μG π hπ v ℓ
  have hsmooth : IsSmooth π := hπ.isAdmissible.1
  have hp : Measurable (characterCoefficientProduct cρ cπ hc Θ hval v ℓ) :=
    measurable_characterCoefficientProduct cρ cπ hc hsmooth Θ hval v ℓ
  refine ((integrable_characterCoefficientProduct_iff_degreeWindow hn μG cρ cπ hc hsmooth Θ
    hval v ℓ μ).mpr ?_).2
  refine (hI.const_mul (max C 0)).mono' ?_ (Filter.Eventually.of_forall fun g => ?_)
  · have hpull : (fun g => regularCharacterExtension Θ g * star (ℓ.val (π g v))) =
        characterCoefficientProduct cρ cπ hc Θ hval v ℓ ∘ QuotientGroup.mk :=
      funext fun g => (characterCoefficientProduct_mk cρ cπ hc Θ hval v ℓ g).symm
    rw [hpull]
    exact (hp.comp (QuotientGroup.isQuotientMap_mk _).continuous.measurable).aestronglyMeasurable
  · have hcoef : 0 ≤ (Real.sqrt
        (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)))⁻¹ *
          ‖ℓ.val (π g v)‖ :=
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)
    by_cases hg : IsRegularSemisimple g
    · obtain ⟨hu, he⟩ := det_ordinaryWeylDifferential g hg
      have hD : weylDiscriminant g ≠ 0 := by
        rw [← he]
        exact hu.ne_zero
      have hs : 0 < Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)) :=
        Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos hD)
      rw [regularCharacterExtension, Set.indicator_of_mem (show g ∈ {g | IsRegularSemisimple g}
        from hg), norm_mul, norm_star]
      calc ‖Θ g‖ * ‖ℓ.val (π g v)‖
          = (‖Θ g‖ * Real.sqrt
              (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g))) *
            ((Real.sqrt
              (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)))⁻¹ *
              ‖ℓ.val (π g v)‖) := by
            field_simp
        _ ≤ max C 0 * ((Real.sqrt
              (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)))⁻¹ *
              ‖ℓ.val (π g v)‖) :=
            mul_le_mul_of_nonneg_right (le_max_of_le_left (hC g (Θ g) hg (hval g hg))) hcoef
    · rw [regularCharacterExtension, Set.indicator_of_notMem (show g ∉ {g | IsRegularSemisimple g}
        from hg), zero_mul, norm_zero]
      exact mul_nonneg (le_max_right C 0) hcoef

end Langlands.BaseChange
