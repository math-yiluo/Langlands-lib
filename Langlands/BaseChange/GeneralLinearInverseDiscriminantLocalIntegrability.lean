import Langlands.Algebra.MatrixSplitDefect
import Langlands.BaseChange.GeneralLinearGroupLieDiscriminants
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanLogMajorant
import Langlands.HarmonicAnalysis.UnitConjugation.RegularDiscriminantTransport
import Langlands.HarmonicAnalysis.UnitConjugation.RegularMatrixProduct
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierRegularityProof
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarDensity

/-! # Local integrability of the inverse square root of the Weyl discriminant -/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis HarmonicAnalysis.UnitConjugation JacquetLanglands MeasureTheory Set
open scoped ENNReal NNReal TensorProduct

universe u

private abbrev Mat (F : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) F

/-- The rank of the full matrix algebra with the commutator bracket. -/
theorem lieAlgebraRank_generalLinear (F : Type u) [Field F] (n : ℕ) :
    lieAlgebraRank F (Mat F n) = n := by
  let E := AlgebraicClosure F
  let e : E ⊗[F] Mat F n ≃ₐ[E] Mat E n := CentralSimple.matrixBaseChangeChart
  let e' := e.trans (AlgEquiv.funUnique E Unit (Mat E n)).symm
  rw [← (regularScalarExtension F E (Mat F n)).1]
  simpa using (regularMatrixProduct E (E ⊗[F] Mat F n) Unit (fun _ => n) e').1

/-- For a regular semisimple unit, the distinguished commutator coefficient
is the Weyl discriminant times the determinant factor. -/
theorem adjointEta_generalLinear_eq {F : Type u} [Field F] {n : ℕ}
    (g : GeneralLinear n F) (hg : IsRegularSemisimple g) :
    adjointEta F g.val = weylDiscriminant g * g.val.det ^ (n - 1) := by
  rw [adjointEta, lieAlgebraRank_generalLinear]
  exact generalLinearGroupLieDiscriminants g hg

/-- The inverse discriminant square root is locally integrable for every
Borel Haar measure on `GL_n` over a characteristic-zero local field. -/
def GeneralLinearInverseDiscriminantLocalIntegrabilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure],
    LocallyIntegrable
      (fun g => (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (weylDiscriminant g)))⁻¹) μ

set_option maxHeartbeats 500000 in
theorem generalLinearInverseDiscriminantLocalIntegrability :
    GeneralLinearInverseDiscriminantLocalIntegrabilityStatement.{u} := by
  intro F _ _ _ _ _ n _ _ μ _
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : IsModuleTopology F (Mat F n) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  have : IsTopologicalRing (Mat F n) := IsModuleTopology.isTopologicalRing F _
  have : T2Space (Mat F n) := t2Space_of_finiteDimensional F _
  have : LocallyCompactSpace (Mat F n) := locallyCompactSpace_of_finiteDimensional F _
  have : SecondCountableTopology (Mat F n) := secondCountableTopology_of_finiteDimensional F _
  let : MeasurableSpace (Mat F n) := borel _
  have : BorelSpace (Mat F n) := ⟨rfl⟩
  have hval := finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat F n)
  have : LocallyCompactSpace (GeneralLinear n F) := hval.locallyCompactSpace
  have : SecondCountableTopology (GeneralLinear n F) := hval.isEmbedding.secondCountableTopology
  have : T2Space (GeneralLinear n F) := hval.isEmbedding.t2Space
  have : TotallyDisconnectedSpace (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let ν : Measure (Mat F n) := Measure.addHaar
  have : ν.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure (Mat F n)).IsAddHaarMeasure
  let a := LocalField.residueNormalizedAbsoluteValue F
  let h (X : Mat F n) := (Real.sqrt (a (adjointEta F X)))⁻¹
  have hh : LocallyIntegrable h ν := by
    simpa only [h, pow_zero, one_div, (haarAbsoluteValueComparison F).1] using
      locallyIntegrable_cartanLogMajorant_of_normalizedBound F normalizedCartanOrbitalBound ν 0
  obtain ⟨w, _, _, hw⟩ := unitHaarDensity hval ν
  let νG : Measure (GeneralLinear n F) :=
    (ν.comap Units.val).withDensity fun g => (w g : ℝ≥0∞)
  have : νG.IsHaarMeasure := hw
  have hscale := Measure.isMulLeftInvariant_eq_smul μ νG
  let d (g : GeneralLinear n F) := Real.sqrt (a (g.val.det ^ (n - 1)))
  have hd : Continuous d :=
    Real.continuous_sqrt.comp ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
      (Units.continuous_val.matrix_det.pow _))
  have hreg : ∀ᵐ g ∂μ, IsRegularSemisimple g := by
    borelize (GeneralLinear n F)
    exact ae_iff.mpr ((regularSemisimpleOpenConull F n).2 μ)
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hKc : IsCompact (Units.val '' K) := hK.image hval.continuous
  have hKsub : Units.val '' K ⊆ range (Units.val : GeneralLinear n F → Mat F n) :=
    image_subset_range _ _
  have hKh := (hval.measurableEmbedding.integrableOn_iff_comap hKsub).mp
    (hh.integrableOn_isCompact hKc)
  rw [preimage_image_eq _ Units.val_injective] at hKh
  let v (g : GeneralLinear n F) := (w g : ℝ) * d g
  have hv : Continuous v := (NNReal.continuous_coe.comp w.continuous).mul hd
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
  have hInt := hKh.bdd_mul hv.measurable.aestronglyMeasurable
    (ae_restrict_mem hK.measurableSet |>.mono hC)
  have hInt' : IntegrableOn (fun g => d g * h g.val) K νG := by
    rw [IntegrableOn, show νG = (ν.comap Units.val).withDensity
      (fun g => (w g : ℝ≥0∞)) from rfl, restrict_withDensity hK.measurableSet,
      integrable_withDensity_iff_integrable_coe_smul w.continuous.measurable]
    simpa only [v, smul_eq_mul, mul_assoc, Function.comp_apply] using hInt
  have hIntμ : IntegrableOn (fun g => d g * h g.val) K μ := by
    rw [hscale, IntegrableOn, Measure.restrict_smul]
    exact hInt'.smul_measure_nnreal
  refine hIntμ.congr (ae_restrict_of_ae <| hreg.mono fun g hg => ?_)
  have hd₀ : d g ≠ 0 :=
    (Real.sqrt_pos_of_pos (AbsoluteValue.pos _ (pow_ne_zero _ g.det_ne_zero))).ne'
  dsimp only [h, d] at hd₀ ⊢
  rw [adjointEta_generalLinear_eq g hg, map_mul, Real.sqrt_mul (AbsoluteValue.nonneg _ _),
    mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hd₀, one_mul]

end Langlands.BaseChange
