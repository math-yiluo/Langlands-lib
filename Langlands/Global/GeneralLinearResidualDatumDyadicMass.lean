import Langlands.Global.GeneralLinearResidualDatumPoleSegments
import Langlands.Global.GeneralLinearResidualRelativeCoordinates
import Langlands.Global.GeneralLinearResidualDatumResidueDenominator

/-! # Dyadic mass bounds for weighted plane kernels -/
noncomputable section
open Langlands.Analysis MeasureTheory NumberField Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}
namespace HeightIntervalChart

/-- Integrable kernels with polynomial mass in the number of dyadic scales. -/
def HasDyadicMass (D : HeightIntervalChart b) (K : ℕ → IntervalCentreEuclideanSpace D.m D.d → ℂ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → Integrable (K n) ∧
    (∫ v, ‖K n v‖) ≤ B * (n : ℝ) ^ (D.k - 1)

end HeightIntervalChart
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}
namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {g : Fin C.l → (Fin b → ℂ) → ℂ}
    {D : HeightIntervalChart b} {f : (Fin b → ℝ) → ℂ}
local notation "E" => IntervalCentreEuclideanSpace D.m D.d
local notation "eD" => intervalCentreEuclideanEquiv D.m D.d D.hm

theorem laplaceWeight_dilated_decay (p : ℕ) (hD : D.MatchesRanks d) (hk : 0 < D.k - 1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i : Fin C.l) (r : D.Centre) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 1 ≤ T → ∀ v,
      (1 + ‖v‖) ^ p * ‖C.laplaceWeight f i (D.planeParameter ((1 + T⁻¹) • r) v)‖ ≤ M := by
  have hex : ∃ (u : E) (a : ℝ), ‖u‖ = 1 ∧ 0 ≤ a ∧ a • (eD).symm u = r := by
    by_cases hr : (0 : D.Centre) = r
    · have : Nontrivial E := Module.finrank_pos_iff.mp (D.finrank_plane ▸ hk)
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact ⟨‖v‖⁻¹ • v, 0, by rw [norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)], le_rfl, by rw [zero_smul, hr]⟩
    obtain ⟨u, a, hu, ha, he, _⟩ := D.exists_segmentCentre hr
    exact ⟨u, a, hu, ha.le, by simpa only [HeightIntervalChart.segmentCentre, zero_add] using he⟩
  obtain ⟨u, a, hu, ha, he⟩ := hex
  obtain ⟨M, hm, hM⟩ := C.laplaceWeight_strip hf hs i D hD r hu 0 a p
  refine ⟨M, hm, fun T ht v => ?_⟩
  have ht' : 0 < T := one_pos.trans_le ht
  let e := unitLineCoordinates u hu
  have hb : T⁻¹ * a ∈ Icc (0 : ℝ) a := ⟨by positivity,
    mul_le_of_le_one_left ha (inv_le_one_of_one_le₀ ht)⟩
  have h := hM (e.symm v).1 (((T⁻¹ * a : ℝ) : ℂ) + (e.symm v).2 * Complex.I) (by simpa using hb)
  have heq : r + (T⁻¹ * a) • (eD).symm u = (1 + T⁻¹) • r := by
    rw [mul_smul, he, add_smul, one_smul]
  simpa only [e, D.lineParameter_eq_planeParameter r hu (T⁻¹ * a) v, heq, Complex.add_im,
    Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add, Prod.mk.eta,
    LinearEquiv.apply_symm_apply] using h

private theorem absorb_decay {u w h m A M B X P : ℝ} {N q : ℕ}
    (hu : 0 ≤ u) (hh : 0 ≤ h) (hm : 0 ≤ m) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hx : 0 ≤ X) (hP : 0 ≤ P) (hb' : B ≤ X * u)
    (h₁ : u ^ (N + q) * h ≤ M) (h₂ : w ≤ A * B ^ N * P) (h₃ : P ≤ m * (2 * u) ^ q) :
    h * w ≤ (M * A * X ^ N * 2 ^ q) * m := by
  calc
    h * w ≤ h * (A * B ^ N * P) := by gcongr
    _ ≤ h * (A * (X * u) ^ N * (m * (2 * u) ^ q)) := by gcongr
    _ = (u ^ (N + q) * h) * A * X ^ N * 2 ^ q * m := by rw [pow_add, mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr

variable {hb : 0 < b} {y r : DatumCentreSpace d} {I : Finset (Fin b × Fin b)}
local notation "D₀" => datumSingletonChart d hb

private theorem singleton_dilated_norm (r : DatumCentreSpace d) {T : ℝ} (ht : 1 ≤ T)
    (v : IntervalCentreEuclideanSpace (D₀).m (D₀).d) :
    1 + ‖(D₀).planeParameter ((1 + T⁻¹) • r) v‖ ≤ (1 + 2 * ‖r.val‖) * (1 + ‖v‖) := by
  let x := (1 + T⁻¹) • r
  have he : ‖(D₀).planeParameter x 0‖ ≤ ‖x.val‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    have hi : (D₀).planeParameter x 0 i = (x.val i : ℂ) := by
      simp only [HeightIntervalChart.planeParameter, map_zero]
      simp [datumSingletonChart, intervalArray, intervalExponent]
    rw [hi, Complex.norm_real]
    exact norm_le_pi_norm x.val i
  have ht' : 0 < T := one_pos.trans_le ht
  refine ((D₀).one_add_norm_planeParameter_le x v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add le_rfl
  apply he.trans
  change ‖(1 + T⁻¹) • r.val‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [inv_le_one_of_one_le₀ ht]) (norm_nonneg _)

theorem HasPoleSegments.dyadicMass
    (H : C.HasPoleSegments g (D := D₀) (fun T : ℝ => (1 + T⁻¹) • r) y I)
    (hb' : 1 < b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (k : Fin b)
    (hI : ∀ p ∈ I, 1 ≤ r.val p.1 - r.val p.2)
    (hfar : ∀ p ∈ I, p.1 ≠ k → 2 ≤ r.val p.1 - r.val p.2) (i : Fin C.l) :
    (D₀).HasDyadicMass (fun n : ℕ =>
      let x := (1 + ((2 : ℝ) ^ n)⁻¹) • r
      C.weightedPlaneKernel i (D₀) f x (fun v => g i ((D₀).planeParameter x v))) := by
  let D := D₀
  let q := 2 * (b - 1)
  have hD := HeightIntervalChart.datumSingletonChart_matches d hb
  obtain ⟨A,N,ha,hA⟩ := H.2
  obtain ⟨M,hm,hM⟩ := laplaceWeight_dilated_decay (N + q) hD (by change 0 < b - 1; omega) hf hs i r
  obtain ⟨B,hb₀,hB⟩ := D.relativeMajorant_bound k
  let c := M * A * (1 + 2 * ‖r.val‖) ^ N * 2 ^ q
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c * B, by positivity, fun n hn => ?_⟩
  let T := (2 : ℝ) ^ n
  have ht : 1 ≤ T := one_le_pow₀ (by norm_num)
  have ht' : 0 < T := one_pos.trans_le ht
  let x := (1 + T⁻¹) • r
  let K := C.weightedPlaneKernel i D f x (fun v => g i (D.planeParameter x v))
  have hi : Integrable K := by
    obtain ⟨he, R, m, hR, hr⟩ := (H.1 T ht).left i
    exact C.integrable_weightedPlaneKernel hf hs i D hD x he.aestronglyMeasurable hR m hr
  obtain ⟨hi',hl⟩ := hB n hn
  refine ⟨hi, (integral_mono hi.norm (hi'.const_mul c) ?_).trans ?_⟩
  · intro v
    let z := D.planeParameter x v
    have hre (j : Fin b) : (z j).re = (1 + T⁻¹) * r.val j := singleton_re hb x v j
    have him (j : Fin b) : (z j).im = ((intervalCentreEuclideanEquiv D.m D.d D.hm).symm v).val j := by
      simp [z, D, HeightIntervalChart.planeParameter, datumSingletonChart, intervalArray, intervalExponent]
    have hp := D.relativeMajorant_poles k n v z him I (by
      intro p h
      rw [hre, hre, ← mul_sub]
      exact le_mul_of_one_le_right (by positivity) (hI p h)) (by
      intro p h hk
      rw [hre, hre, ← mul_sub]
      exact (hfar p h hk).trans (le_mul_of_one_le_left (by linarith [hfar p h hk]) (by simp; positivity)))
    change ‖C.laplaceWeight f i z * g i z‖ ≤ c * D.relativeMajorant k n v
    rw [norm_mul]
    exact absorb_decay (by positivity) (norm_nonneg _) (D.relativeMajorant_nonneg k n v)
      ha (by positivity) (by positivity) (by positivity) (singleton_dilated_norm (hb := hb) r ht v)
      (hM T ht v) (hA T ht i v) hp
  · rw [integral_const_mul, mul_assoc c B]
    exact mul_le_mul_of_nonneg_left hl hc

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
