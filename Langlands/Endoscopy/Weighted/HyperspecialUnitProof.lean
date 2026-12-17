import Langlands.Endoscopy.Weighted.HyperspecialUnit

/-! # The hyperspecial unit under changes of Haar measures and heights

The masses of `K` and `T` determine the two Haar multipliers. The general
change of normalization `integralNormalization`, applied with the test
multiplier `a⁻¹`, then gives the quotient measure and the weighted integral.
The discriminant prefactor of `weightedLieIntegral` is unchanged.
-/

namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration MulAction ActionOrbital
open scoped NNReal ENNReal

universe u v w z s l

/-- The ambient mass `a` cancels against the unit `a⁻¹ 1_U`, while the
stabilizer mass `h` remains as the divisor of the multiplier `(c / h) r^dim`. -/
theorem hyperspecialUnit : HyperspecialUnitStatement.{u,v,w,z,s,l} := by
  intro F _ _ _ _ L _ _ _ G _ _ _ _ _ _ _ x H hH _ _ _ _ dg dg' _ _ _ _ dt dt' _ _ _ _ _ _
    ν ν' hν hν' K T a h ha hh hK hK' hT hT'
  -- The closed stabilizer of a locally compact group is locally compact.
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have hdg : dg' = a • dg := haar_eq_smul_of_mass hK hK'
  have hdt : dt' = h • dt := haar_eq_smul_of_mass hT hT'
  obtain ⟨hquot, hint⟩ :=
    integralNormalization.{u,v,w,z} H hH dg dg' dt dt' ν ν' hν hν' a h ha hh hdg hdt
  refine ⟨hquot, ?_⟩
  intro I _ V _ _ _ _ _ W _ _ _ _ _ μ _ μ' _ e c r hc hr hμ Y t U hf Y'
  obtain ⟨hi, he⟩ := hint μ μ' e c a⁻¹ r hc (inv_pos.mpr ha) hr hμ Y t
    (orbitFunction G x (unitTest U)) hf
  refine ⟨?_, ?_⟩
  · rw [orbitFunction_facetUnit]
    exact hi
  · unfold weightedLieIntegral
    rw [orbitFunction_facetUnit, show arthurIntegral ν' μ' Y' _ = _ from he,
      normalizationFactor_unit ha]
    ring

end Langlands.Endoscopy.Weighted
