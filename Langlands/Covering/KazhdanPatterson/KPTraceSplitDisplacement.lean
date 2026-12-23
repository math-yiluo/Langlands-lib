import Langlands.Covering.KazhdanPatterson.KPTraceSplitModulus
import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralGeometry
import Langlands.BaseChange.ArchimedeanParabolicOrbitalDescent

/-! # Radical displacement on the real split torus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.BlockShape BaseChange JacquetLanglands
open GeneralLinear.Iwasawa (diagonalUnits)
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator ENNReal

variable {m : ℕ}
local notation "G" => GeneralLinear m ℝ
local notation "N" => (upperUnipotent m ℝ)
local notation "S" => (singletons m)
local notation "e" => (upperUnipotentContinuousEquivRadical (n := m) ℝ)

section Radical
variable (B : BlockShape m) [MeasurableSpace (B.unipotentRadical ℝ)]
  [BorelSpace (B.unipotentRadical ℝ)]
local notation "U" => (B.unipotentRadical ℝ)

theorem integral_realParabolicDisplacement (d : B.Levi ℝ)
    (hd : relativeParabolicDiscriminant B ℝ d ≠ 0) (ν : Measure U) [ν.IsHaarMeasure]
    {f : U → ℂ} (hf : Continuous f) :
    Real.sqrt ‖relativeParabolicDiscriminant B ℝ d‖ •
      (∫ v, f (parabolicRadicalDisplacement B d v) ∂ν) =
      archimedeanLeviHalfModulus B d • (∫ v, f v ∂ν) := by
  let : LocallyCompactSpace U := B.unipotentRadicalLocallyCompactSpace ℝ
  let : SecondCountableTopology G := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let : SecondCountableTopology (B.parabolic ℝ) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  let V (ij : B.UpperPair) := Matrix (Fin (B.size ij.1.1)) (Fin (B.size ij.1.2)) ℝ
  let : ∀ ij : B.UpperPair, LocallyCompactSpace (V ij) := fun ij => inferInstanceAs
    (LocallyCompactSpace (Fin (B.size ij.1.1) → Fin (B.size ij.1.2) → ℝ))
  let : ∀ ij : B.UpperPair, SecondCountableTopology (V ij) := fun ij => inferInstanceAs
    (SecondCountableTopology (Fin (B.size ij.1.1) → Fin (B.size ij.1.2) → ℝ))
  let μ : ∀ ij, Measure (V ij) := fun _ => Measure.addHaar
  let : ∀ ij, (μ ij).IsAddHaarMeasure := fun _ => inferInstance
  let : ∀ ij, SigmaFinite (μ ij) := fun ij => by infer_instance
  let ν₀ := (Measure.pi μ).map (B.radicalCoordinates ℝ).symm
  let : ν₀.IsHaarMeasure :=
    B.coordinateHaar_of_triangular ℝ HarmonicAnalysis.finiteTriangularTranslation μ
  have hmap := map_parabolicRadicalDisplacement_archimedean B d μ (fun ij => inferInstance) hd
  rw [Algebra.norm_self, MonoidHom.id_apply, ← Real.norm_eq_abs] at hmap
  have hp := Real.sqrt_pos.mpr (norm_pos_iff.mpr hd)
  have hm := archimedeanLeviHalfModulus_pos B d
  rw [isMulLeftInvariant_eq_smul ν ν₀, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, ← integral_map (continuous_parabolicRadicalDisplacement B d).measurable.aemeasurable
      hf.aestronglyMeasurable]
  unfold ν₀
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_comm (Real.sqrt _), smul_comm (archimedeanLeviHalfModulus B d),
    smul_smul (Real.sqrt _), mul_inv_cancel_left₀ hp.ne']

end Radical

/-- Displacement of an upper unipotent conjugator by a real diagonal. -/
def realSplitDisplacement (a : Fin m → ℝˣ) (v : N) : N :=
  (e).symm (parabolicRadicalDisplacement S (singletonLevi ℝ a) (e v))

theorem realSplitDisplacement_val (a : Fin m → ℝˣ) (v : N) :
    (realSplitDisplacement a v).val = (diagonalUnits a)⁻¹ * v.val⁻¹ * diagonalUnits a * v.val := by
  rw [← leviEmbedding_singletonLevi_eq_diagonalUnits]
  rfl

theorem continuous_realSplitDisplacement (a : Fin m → ℝˣ) : Continuous (realSplitDisplacement a) :=
  (e).symm.continuous.comp ((continuous_parabolicRadicalDisplacement S (singletonLevi ℝ a)).comp
    (e).continuous)

theorem integral_realSplitDisplacement [MeasurableSpace (upperUnipotent m ℝ)]
    [BorelSpace (upperUnipotent m ℝ)] (a : Fin m → ℝˣ) (ha : Function.Injective a)
    (ν : Measure N) [ν.IsHaarMeasure] {f : N → ℂ} (hf : Continuous f) :
    Real.sqrt ‖weylDiscriminant (diagonalUnits a)‖ • (∫ v, f (realSplitDisplacement a v) ∂ν) =
      realSplitModulus a • (∫ v, f v ∂ν) := by
  let : MeasurableSpace ((S).unipotentRadical ℝ) := borel _
  have : BorelSpace ((S).unipotentRadical ℝ) := ⟨rfl⟩
  have hreg : IsRegularSemisimple ((S).leviEmbedding ℝ (singletonLevi ℝ a)) := by
    rw [leviEmbedding_singletonLevi_eq_diagonalUnits]
    exact (kp_isRegularSemisimple_diagonalUnits_iff _).mpr ha
  have hc : Continuous (f ∘ (e).symm) := hf.comp (e).symm.continuous
  have h := integral_realParabolicDisplacement S (singletonLevi ℝ a)
    (relativeParabolicDiscriminant_ne_zero S hreg) (ν.map e) hc
  have hme : Measurable (⇑e) := (e).continuous.measurable
  rw [integral_map hme.aemeasurable
    (by exact (hc.comp (continuous_parabolicRadicalDisplacement S (singletonLevi ℝ a))).aestronglyMeasurable),
    integral_map hme.aemeasurable hc.aestronglyMeasurable] at h
  rw [kp_weylDiscriminant_diagonal]
  simp only [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply] at h
  exact h

end Langlands.KazhdanPatterson
