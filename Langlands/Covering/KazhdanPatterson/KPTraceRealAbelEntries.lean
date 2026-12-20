import Langlands.Covering.KazhdanPatterson.KPTraceRealAbelPowers
import Langlands.Covering.KazhdanPatterson.KPTraceSpinIntegral

/-! # The real Abel transform in upper entry coordinates -/

noncomputable section
set_option maxHeartbeats 500000
namespace Langlands.KazhdanPatterson.RealTriangularLift
open Langlands.GeneralLinear Langlands.Global.RankinSelbergGlobal.RealIwasawa
open MeasureTheory MeasureTheory.Measure Matrix Topology KPArchRadial

variable {m : ℕ}
local notation "A" => (Fin m → ℝ)
local notation "N" => (upperUnipotent m ℝ)
local notation "Z" => (UpperEntryPair m → ℝ)

private theorem integral_row_mul (t : A) (F : Z → ℂ) :
    (∫ z, F z) = rowWeight t • ∫ z : Z, F (fun p => Real.exp (t p.1.1) * z p) := by
  let a := fun p : UpperEntryPair m => Real.exp (t p.1.1)
  let L := Matrix.toLin' (diagonal a)
  have hd : L.det = rowWeight t := by rw [LinearMap.det_toLin', Matrix.det_diagonal]; rfl
  have hp : 0 < rowWeight t := Finset.prod_pos fun i _ => Real.exp_pos _
  have hi : Function.Injective L := Matrix.mulVec_injective_of_det_ne_zero
    (by rw [Matrix.det_diagonal]; exact hp.ne')
  have he (z : Z) : (fun p : UpperEntryPair m => Real.exp (t p.1.1) * z p) = L z := by
    change _ = (diagonal a) *ᵥ z
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, a]
  simp_rw [he]
  have hd' : L.det ≠ 0 := hd.trans_ne hp.ne'
  rw [← (L.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)).integral_map F,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd',
    integral_smul_measure, hd, abs_of_pos (inv_pos.mpr hp),
    ENNReal.toReal_ofReal (inv_pos.mpr hp).le, smul_inv_smul₀ hp.ne']

variable {G : Type*} [Group G] [TopologicalSpace G] (D : RealTriangularLift m G)

/-- The lift with diagonal `exp t` and prescribed entries strictly above it. -/
def entry (t : A) (z : Z) : G :=
  D.lift (t, (upperEntryCoordinates m (K := ℝ)).symm (fun p => (Real.exp (t p.1.1))⁻¹ * z p))

theorem continuous_entry (t : A) : Continuous (D.entry t) :=
  D.continuous_lift.comp (continuous_const.prodMk ((upperEntryCoordinates m (K := ℝ)).symm.continuous.comp
    (continuous_pi fun p => continuous_const.mul (continuous_apply p))))

theorem proj_entry (t : A) (z : Z) :
    (D.proj (D.entry t z)).val = realTriangularMatrix (Real.exp ∘ t) z := by
  rw [entry, D.proj_lift, Units.val_mul, torus_val]
  let u := (upperEntryCoordinates m (K := ℝ)).symm (fun p => (Real.exp (t p.1.1))⁻¹ * z p)
  ext i j
  rw [Matrix.diagonal_mul]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [realTriangularMatrix_upper _ _ h, upperEntryCoordinates_symm_upper _ h]
    exact mul_inv_cancel_left₀ (Real.exp_pos _).ne' _
  · rw [realTriangularMatrix_diag, u.property.2, mul_one]; rfl
  · rw [realTriangularMatrix_lower _ _ h, u.property.1 h, mul_zero]

theorem isClosedEmbedding_entry [T2Space G] (t : A) : IsClosedEmbedding (D.entry t) := by
  let f := fun g : G => fun p : UpperEntryPair m => (D.proj g).val p.1.1 p.1.2
  have hf : Continuous f := by
    have h := D.continuous_proj
    unfold f
    fun_prop
  exact Function.LeftInverse.isClosedEmbedding (f := f) (fun z => by
    funext p
    simp only [f, D.proj_entry, realTriangularMatrix_upper _ _ p.2]) hf (D.continuous_entry t)

theorem exp_double (t : A) : Real.exp ∘ ((2 : ℝ) • t) = (Real.exp ∘ t) ^ 2 := by
  funext i
  simp [two_mul, Real.exp_add, sq]

variable [MeasurableSpace (upperUnipotent m ℝ)]

/-- Haar measure giving the upper unipotent entries product Lebesgue measure. -/
def realUnipotentVolume : Measure N :=
  Measure.map (upperEntryCoordinates m (K := ℝ)).symm volume

variable [BorelSpace (upperUnipotent m ℝ)]

instance : IsHaarMeasure (realUnipotentVolume (m := m)) := by
  let ν : Langlands.HarmonicAnalysis.AdditiveHaarMeasure ℝ :=
    ⟨volume, inferInstance, inferInstance⟩
  let : SigmaFinite ν.measure := inferInstanceAs (SigmaFinite (volume : Measure ℝ))
  exact upperEntryProductMeasure_isHaar (d := m) ν

instance : SigmaFinite (realUnipotentVolume (m := m)) :=
  (upperEntryCoordinates m (K := ℝ)).symm.toMeasurableEquiv.sigmaFinite_map

theorem abel_eq_integral_entry (F : G → ℂ) (t : A) :
    D.abel realUnipotentVolume F t = ∫ z, F (D.entry t z) := by
  rw [abel, average, realUnipotentVolume,
    (upperEntryCoordinates m (K := ℝ)).symm.isClosedEmbedding.integral_map,
    integral_row_mul t (fun z => F (D.entry t z)), Complex.real_smul]
  simp only [entry, inv_mul_cancel_left₀ (Real.exp_pos _).ne']

/-- Compare Abel transforms using the regular singular frames on each triangular slice. -/
theorem abel_double [T2Space G] {H : Type*} [Group H] [TopologicalSpace H] [T2Space H]
    (E : RealTriangularLift m H) {F : G → ℂ} {J : H → ℂ}
    (hf : Continuous F) (hfc : HasCompactSupport F) (hj : Continuous J) (hjc : HasCompactSupport J)
    (t : A) {s : Z → RealCliffordSpin m} (hs : IsSpinTriangular (Real.exp ∘ ((2 : ℝ) • t)) s)
    (h : ∀ y z : Z, ∀ u : A, StrictMono (u ^ 2) → ∀ L R L' R',
      RealSingularFrames (D.proj (D.entry t y)).val u L R →
      RealSingularFrames (E.proj (E.entry ((2 : ℝ) • t) z)).val (u ^ 2) L' R' →
      realSpinTrace m (s z) • F (D.entry t y) =
        Real.sqrt (triangularWeight 2 (u ^ 2)) • J (E.entry ((2 : ℝ) • t) z)) :
    D.abel realUnipotentVolume F t = E.abel realUnipotentVolume J ((2 : ℝ) • t) := by
  rw [abel_eq_integral_entry, abel_eq_integral_entry]
  rw [exp_double] at hs
  simp only [proj_entry, exp_double] at h
  have hc := hf.comp (D.continuous_entry t)
  exact integral_spinTriangular (fun i => Real.exp_pos (t i)) hs hc.measurable
    (hc.integrable_of_hasCompactSupport (hfc.comp_isClosedEmbedding (D.isClosedEmbedding_entry t)))
    (hj.comp (E.continuous_entry _)) (hjc.comp_isClosedEmbedding (E.isClosedEmbedding_entry _)) h

end Langlands.KazhdanPatterson.RealTriangularLift
