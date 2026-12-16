import Langlands.Covering.KazhdanPatterson.KPArchUnipotentConvolution
import Langlands.Covering.KazhdanPatterson.KPArchNormalizedWeight

/-! # Normalization of the Abel transform over the complex numbers -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Archimedean Langlands.GeneralLinear Langlands.Hecke
open Langlands.Global.RankinSelbergGlobal.ComplexLocalWhittakerGauge (logTorus logTorus_val)
open MeasureTheory MeasureTheory.Measure Matrix
open scoped Matrix.Norms.Operator NNReal

variable {k : ℕ}
local notation "G" => Langlands.GeneralLinear k ℂ
local notation "N" => Langlands.GeneralLinear.upperUnipotent k ℂ
local notation "K" => unitaryCompact ℂ k
local notation "A" => Fin k → ℝ
local notation "Mat" => Matrix (Fin k) (Fin k) ℂ
local notation "Z" => UpperEntryPair k → ℂ

/-- Pulling an integral back along independent complex coordinate dilations. -/
theorem integral_coordinate_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (ha : ∀ i, a i ≠ 0) (F : (ι → ℂ) → ℂ) :
    (∫ z, F z) = ‖∏ i, a i‖ ^ 2 • ∫ z : ι → ℂ, F (fun i => a i * z i) := by
  let L := (Matrix.toLin' (diagonal a)).restrictScalars ℝ
  have hd : L.det = ‖∏ i, a i‖ ^ 2 := by
    unfold L
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin',
      Algebra.norm_complex_apply, Matrix.det_diagonal, Complex.normSq_eq_norm_sq]
  have hp : 0 < ‖∏ i, a i‖ ^ 2 := pow_pos (norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr
    (fun i _ => ha i))) _
  have hi : Function.Injective L := Matrix.mulVec_injective_of_det_ne_zero
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => ha i)
  have he (z : ι → ℂ) : (fun i => a i * z i) = L z := by
    change _ = (diagonal a) *ᵥ z
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  simp_rw [he]
  have hd' : L.det ≠ 0 := hd.trans_ne hp.ne'
  rw [← (L.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)).integral_map F,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd',
    integral_smul_measure, hd, abs_of_pos (inv_pos.mpr hp),
    ENNReal.toReal_ofReal (inv_pos.mpr hp).le, smul_inv_smul₀ hp.ne']

/-- Positive entries on the diagonal in logarithmic coordinates. -/
def expDiagonal (t : A) (i : Fin k) : ℂ := Real.exp (t i)

theorem expDiagonal_ne_zero (t : A) (i : Fin k) : expDiagonal t i ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem logTorus_mul_upper (t : A) (z : Z) :
    (logTorus t * ((upperEntryCoordinates k).symm z : G)).val =
      triangularMatrix (expDiagonal t) (fun p => expDiagonal t p.1.1 * z p) := by
  rw [Units.val_mul, logTorus_val]
  ext i j
  rw [Matrix.diagonal_mul]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [triangularMatrix_upper _ _ h, upperEntryCoordinates_symm_upper _ h]
    rfl
  · rw [triangularMatrix_diag, ((upperEntryCoordinates k).symm z).property.2, mul_one]
    rfl
  · rw [triangularMatrix_lower _ _ h, ((upperEntryCoordinates k).symm z).property.1 h, mul_zero]

/-- The square root of the complex triangular modulus in logarithmic coordinates. -/
def abelCharacter (t : A) : ℝ :=
  (‖∏ i, expDiagonal t i‖ ^ (k-1))⁻¹ * ‖∏ p : UpperEntryPair k, expDiagonal t p.1.1‖ ^ 2

theorem abelCharacter_add (s t : A) : abelCharacter (s+t) = abelCharacter s * abelCharacter t := by
  simp only [abelCharacter, expDiagonal, Pi.add_apply, Real.exp_add, Complex.ofReal_mul,
    Finset.prod_mul_distrib, norm_mul, mul_pow, mul_inv]
  ring

/-- The Abel transform using product Lebesgue measure on unipotent entries. -/
def abelTransform (F : G → ℂ) (t : A) : ℂ :=
  abelCharacter t • ∫ z : Z, F (logTorus t * ((upperEntryCoordinates k).symm z : G))

theorem abelTransform_restrict (F : Mat → ℂ) (t : A) :
    abelTransform (fun g => F g.val) t = abelIntegral (expDiagonal t) F := by
  rw [abelIntegral, triangularIntegral, integral_coordinate_mul
    (fun p : UpperEntryPair k => expDiagonal t p.1.1) (fun p => expDiagonal_ne_zero _ _),
    ← mul_smul, abelTransform, abelCharacter]
  simp only [logTorus_mul_upper]

variable [MeasurableSpace (Langlands.GeneralLinear k ℂ)]
  [BorelSpace (Langlands.GeneralLinear k ℂ)]

/-- Haar measure with ordinary Lebesgue measure on the complex entries. -/
def unipotentVolume : Measure N :=
  Measure.map (upperEntryCoordinates k («K» := ℂ)).symm volume

instance : IsHaarMeasure (unipotentVolume (k := k)) := by
  let m : Langlands.HarmonicAnalysis.AdditiveHaarMeasure ℂ :=
    ⟨volume, inferInstance, inferInstance⟩
  let : SigmaFinite m.measure := inferInstanceAs (SigmaFinite (volume : Measure ℂ))
  exact upperEntryProductMeasure_isHaar (d := k) m

instance : SigmaFinite (unipotentVolume (k := k)) :=
  (upperEntryCoordinates k («K» := ℂ)).symm.toMeasurableEquiv.sigmaFinite_map

theorem abelTransform_eq (F : G → ℂ) (t : A) :
    abelTransform F t = (abelCharacter t : ℂ) * unipotentAverage unipotentVolume F t := by
  rw [abelTransform, Complex.real_smul, unipotentAverage, unipotentVolume,
    (upperEntryCoordinates k («K» := ℂ)).symm.isClosedEmbedding.integral_map]

/-- The character twist preserves the convolution formula with the same Haar factor. -/
theorem exists_abelTransform_convolution (μ : Measure G) [IsHaarMeasure μ] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ F H : G → ℂ,
      Continuous F → HasCompactSupport F → Continuous H → HasCompactSupport H →
      (∀ g : G, ∀ u : K, F (g * u.val) = F g) →
      (∀ g : G, ∀ u : K, H (u.val * g) = H g) → ∀ t : A,
      abelTransform (convolutionIntegral μ F H) t = (c : ℂ) *
        ∫ s, abelTransform F s * abelTransform H (t-s) := by
  obtain ⟨c,hc,he⟩ := exists_unipotentAverage_convolution μ unipotentVolume
  refine ⟨c,hc,?_⟩
  intro F H hf hfc hh hhc hfr hhl t
  rw [abelTransform_eq, he F H hf hfc hh hhc hfr hhl, mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  have ha : abelCharacter t = abelCharacter s * abelCharacter (t-s) := by
    rw [← abelCharacter_add, add_sub_cancel]
  simp only [abelTransform_eq, ha, Complex.ofReal_mul]
  ring

end Langlands.KazhdanPatterson.KPArchRadial
