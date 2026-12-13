import Langlands.BaseChange.SquareIntegrableCoefficientDiscriminantIntegrability
import Langlands.BaseChange.GeneralLinearActualXiBound
import Langlands.BaseChange.GeneralLinearMinorWeightBound
import Langlands.BaseChange.GeneralLinearRationalMatrixHeight
import Langlands.Covering.KazhdanPatterson.KPCharacterLift

/-! # The discriminant-weighted norm of a Schwartz function -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.KazhdanPatterson

open BaseChange HarishChandraSchwartz GroupScheme JacquetLanglands
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ}

local notation "B" => GeneralLinear r F

/-- The norm weighted by the inverse square root of the absolute Weyl discriminant. -/
def kpDiscriminantNorm (f : B → ℂ) (g : B) : ℝ :=
  (kpWeylDiscriminantFactor g)⁻¹ * ‖f g‖

theorem measurable_kpDiscriminantNorm [MeasurableSpace B] [BorelSpace B]
    {f : B → ℂ} (hf : Measurable f) : Measurable (kpDiscriminantNorm f) :=
  (Real.continuous_sqrt.comp ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
    continuous_weylDiscriminant)).measurable.inv.mul hf.norm

set_option maxHeartbeats 1600000 in
/-- On the standard determinant window the discriminant-weighted norm is
integrable for the Schwartz space defined by minors and matrix height. -/
theorem integrableOn_kpDiscriminantNorm [CharZero F] (hr : 0 < r)
    [MeasurableSpace B] [BorelSpace B] (νG : Measure B) [νG.IsHaarMeasure]
    {f : B → ℂ} (hf : f ∈ schwartzSubmodule (minorSphericalWeight F r) (matrixHeight F r)) :
    IntegrableOn (kpDiscriminantNorm f) (degreeWindow (determinantOrder F r) r 0) νG := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Smooth (GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of F)).X.hom :=
    (isConnectedReductive_generalLinear F (Fin r)).smooth
  have : Nonempty (CompactOpenSubgroup B) := by
    obtain ⟨L, hL, -⟩ := LocalFieldTopology.generalLinear_compactOpen F r Set.univ Filter.univ_mem
    exact ⟨⟨L, hL⟩⟩
  obtain ⟨K, hK⟩ := (mem_schwartzSubmodule_iff _ _).mp hf
  have hfc := continuous_of_mem_levelSubmodule (H := K) hK
  let e := GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv r F
  have hKc := GeneralLinearActual.isCompact_K₀ F r
  have hPK := GeneralLinearActual.isIwasawaPair_K₀ F r
  obtain ⟨s, hs⟩ := generalLinearSchwartzDiscriminantIntegrability_of_orbitalLogBound
    generalLinearSchwartzOrbitalLogBound F r hr hKc hPK νG
  let C := (nu (minorSphericalWeight F r) (matrixHeight F r) s f).toReal
  refine (hs.integrable.const_mul C).mono' (measurable_kpDiscriminantNorm
    hfc.measurable).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hD : 0 ≤ (kpWeylDiscriminantFactor g)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hΞ := minorSphericalWeight_le_rationalXi (GeneralLinearActual.ν₀ F r)
    (GeneralLinearActual.ν₀_strictAnti F r) (GeneralLinearActual.isOpen_K₀ F r) hKc hPK
    (fun k hk => entryNorm_le_one_of_mem_standardIntegralModel k hk) (e.symm g)
  change minorSphericalWeight F r (e (e.symm g)) ≤ _ at hΞ
  rw [e.apply_symm_apply] at hΞ
  change ‖(kpWeylDiscriminantFactor g)⁻¹ * ‖f g‖‖ ≤ C * ((kpWeylDiscriminantFactor g)⁻¹ * _)
  rw [Real.norm_of_nonneg (mul_nonneg hD (norm_nonneg _)), mul_left_comm C,
    rationalHeight_id_eq_matrixHeight g]
  refine mul_le_mul_of_nonneg_left ((norm_le_of_nu minorSphericalWeight_pos matrixHeight_nonneg
    (hK.2 s).ne g).trans (mul_le_mul_of_nonneg_left ?_ hC)) hD
  exact mul_le_mul_of_nonneg_right hΞ (Real.rpow_nonneg
    (add_nonneg zero_le_one (matrixHeight_nonneg g)) _)

end Langlands.KazhdanPatterson
