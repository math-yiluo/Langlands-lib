import Langlands.Covering.KazhdanPatterson.KPArchRadialWeight

/-! # A weighted comparison for real columns -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson.KPArchRadial
open Finset MeasureTheory Matrix
open scoped ENNReal

variable {k : ℕ}

theorem powerDiff_two (a b : ℝ) : powerDiff 2 a b = a + b := by
  simp [powerDiff, sum_range_succ, add_comm]

/-- The positive factor compensating for the real column density
when the two spectra are squared. -/
def realColumnWeight (x : Fin k → ℝ) (u : Fin (k+1) → ℝ) : ℝ :=
  Real.sqrt ((∏ i, ∏ j, (x i + u j)) /
    (2 ^ k * (∏ i, x i) * powerWeight 2 x * powerWeight 2 u))

theorem realColumnWeight_pos {x : Fin k → ℝ} {u : Fin (k+1) → ℝ}
    (hx : ∀ i, 0 < x i) (hu : ∀ j, 0 < u j) : 0 < realColumnWeight x u :=
  Real.sqrt_pos.mpr (div_pos (prod_pos fun _ _ => prod_pos fun _ _ => add_pos (hx _) (hu _))
    (mul_pos (mul_pos (mul_pos (by positivity) (prod_pos fun _ _ => hx _))
      (powerWeight_pos (by decide) hx)) (powerWeight_pos (by decide) hu)))

private theorem prod_offDiagSum {x : Fin k → ℝ} (hx : ∀ i, 0 < x i) :
    ∏ i, ∏ j ∈ univ.erase i, (x i + x j) = powerWeight 2 x ^ 2 := by
  have he := prod_powerDiff 2 x
  simp only [powerDiff_two, Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
  have he' (i : Fin k) : ∏ j, (x i + x j) =
      (2 * x i) * ∏ j ∈ univ.erase i, (x i + x j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), two_mul]
  simp only [he', prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at he
  have h : 0 < 2 ^ k * ∏ i, x i := mul_pos (by positivity) (prod_pos fun _ _ => hx _)
  rw [mul_comm] at he
  exact mul_right_cancel₀ h.ne' he

private theorem columnSquares_sq (x y : Fin k → ℝ) (P : ℝ) (i : Fin k) :
    columnSquares (x ^ 2) (P ^ 2) (y ^ 2) i =
      ((∏ j, (x i + withProduct P y j)) / (x i * ∏ j ∈ univ.erase i, (x i + x j))) *
      columnSquares x P y i := by
  rw [Fin.prod_univ_succ]
  simp only [columnSquares, nodeFactor, withProduct_pow, Pi.pow_apply, withProduct_succ,
    ← powerDiff_mul, powerDiff_two, prod_mul_distrib]
  simp only [div_eq_mul_inv, mul_inv, sq]
  ring

theorem prod_columnSquares_sq {x y : Fin k → ℝ} {P : ℝ}
    (hx : ∀ i, 0 < x i) (hu : ∀ j, 0 < withProduct P y j) :
    (∏ i, columnSquares (x ^ 2) (P ^ 2) (y ^ 2) i) =
      realColumnWeight x (withProduct P y) ^ 2 * columnWeight 2 x (withProduct P y) *
        ∏ i, columnSquares x P y i := by
  simp only [columnSquares_sq, prod_mul_distrib, prod_div_distrib, prod_offDiagSum hx]
  apply congrArg (· * ∏ i, columnSquares x P y i)
  have h := powerWeight_pos (n := 2) (by decide) hx
  have h' := powerWeight_pos (n := 2) (by decide) hu
  have hx' : 0 < ∏ i, x i := prod_pos fun _ _ => hx _
  have hp : 0 < ∏ i, ∏ j, (x i + withProduct P y j) :=
    prod_pos fun _ _ => prod_pos fun _ _ => add_pos (hx _) (hu _)
  rw [realColumnWeight, Real.sq_sqrt (by positivity), columnWeight, Nat.cast_ofNat]
  field_simp

private theorem map_real_abs_volume :
    Measure.map (fun x : ℝ => |x|) volume =
      (2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  let μ := Measure.map (fun x : ℝ => |x|) volume
  let ν := (2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Set.Ioi 0)
  have hμ (a : ℝ) : μ (Set.Iic a) = 2 * ENNReal.ofReal a := by
    unfold μ
    rw [Measure.map_apply (show Measurable (fun x : ℝ => |x|) by fun_prop) measurableSet_Iic,
      show (fun x : ℝ => |x|) ⁻¹' Set.Iic a = Set.Icc (-a) a by ext x; exact abs_le (a := x) (b := a),
      Real.volume_Icc, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_mul (by norm_num)]
    simp
  have he (a : ℝ) : μ (Set.Iic a) = ν (Set.Iic a) := by
    unfold ν
    rw [hμ, Measure.smul_apply, Measure.restrict_apply measurableSet_Iic,
      show Set.Iic a ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 a by ext; simp [and_comm], Real.volume_Ioc]
    simp
  have hfin (a : ℝ) : μ (Set.Iic a) ≠ ∞ := by rw [hμ]; finiteness
  refine Measure.ext_of_Ioc' μ ν (fun a b _ => ?_) (fun a b hab => ?_)
  · exact ne_top_of_le_ne_top (hfin b) (measure_mono Set.Ioc_subset_Iic_self)
  · rw [← Set.Iic_sdiff_Iic,
      measure_sdiff (μ := μ) (Set.Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (hfin a),
      measure_sdiff (μ := ν) (Set.Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
        (by rw [← he]; exact hfin a), he, he]

private theorem map_column_abs_volume (k : ℕ) :
    Measure.map (fun z : Fin k → ℝ => fun i => |z i|) volume =
      (2 : ℝ≥0∞) ^ k • (volume : Measure (Fin k → ℝ)).restrict {t | ∀ i, 0 < t i} := by
  have : SigmaFinite ((2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
    rw [← ENNReal.coe_ofNat, Measure.coe_nnreal_smul]
    infer_instance
  have : SigmaFinite (Measure.map (fun x : ℝ => |x|) volume) := by
    rw [map_real_abs_volume]
    infer_instance
  rw [volume_pi,
    show {t : Fin k → ℝ | ∀ i, 0 < t i} = Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)) by
      ext; simp, Measure.restrict_pi_pi,
    Measure.pi_map_pi (fun _ => (show Measurable (fun x : ℝ => |x|) by fun_prop).aemeasurable)]
  simp only [map_real_abs_volume]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, Measure.pi_pi]
  simp [Finset.prod_mul_distrib]

private def rootColumn (t : Fin k → ℝ) (i : Fin k) : ℝ := Real.sqrt (t i)

private theorem sq_rootColumn {t : Fin k → ℝ} (ht : ∀ i, 0 < t i) : rootColumn t ^ 2 = t :=
  funext fun i => Real.sq_sqrt (ht i).le

private theorem integral_rootColumn {F : (Fin k → ℝ) → ℂ} (hF : Measurable F)
    (hr : ∀ t : Fin k → ℝ, (∀ i, 0 < t i) → ∀ v, v ^ 2 = t → F v = F (rootColumn t)) :
    (∫ v, F v) = ∫ t in {t | ∀ i, 0 < t i}, (Real.sqrt (∏ i, t i))⁻¹ • F (rootColumn t) := by
  let s : Set (Fin k → ℝ) := {t | ∀ i, 0 < t i}
  have hs : MeasurableSet s := by
    unfold s
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  let a := fun z : Fin k → ℝ => fun i => |z i|
  have ha : Measurable a := by unfold a; fun_prop
  have he : ∀ᵐ z ∂volume, a z ∈ s := by
    apply ae_of_ae_map ha.aemeasurable (p := fun t => t ∈ s)
    rw [show Measure.map a volume = _ from map_column_abs_volume k]
    exact Measure.ae_smul_measure (ae_restrict_mem hs) _
  have h := integral_map (μ := volume) ha.aemeasurable hF.aestronglyMeasurable
  rw [show Measure.map a volume = _ from map_column_abs_volume k, integral_smul_measure,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← integral_smul] at h
  let D := fun (y : Fin k → ℝ) i => (2 * y i) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i
  have hd (y : Fin k → ℝ) (_ : y ∈ s) :
      HasFDerivWithinAt (fun z : Fin k → ℝ => z ^ 2) (ContinuousLinearMap.pi (D y)) s y := by
    apply HasFDerivAt.hasFDerivWithinAt
    refine hasFDerivAt_pi.mpr fun i => ?_
    simpa only [D, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using!
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin k => ℝ) i y).pow 2
  have hdet (y : Fin k → ℝ) : (ContinuousLinearMap.pi (D y)).det = 2 ^ k * ∏ i, y i := by
    have he' : LinearMap.toMatrix' (ContinuousLinearMap.pi (D y)).toLinearMap =
        diagonal (fun i => 2 * y i) := by
      ext i j
      change D y i (Pi.single j 1) = _
      simp [D, diagonal_apply, Pi.single_apply]
    change LinearMap.det (ContinuousLinearMap.pi (D y)).toLinearMap = _
    rw [← LinearMap.det_toMatrix', he', det_diagonal, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]
  have hb : Set.BijOn (fun z : Fin k → ℝ => z ^ 2) s s :=
    ⟨fun _ hz i => pow_pos (hz i) _,
      fun _ hz _ hw hzw => funext fun i =>
        (sq_eq_sq₀ (hz i).le (hw i).le).mp (congrFun hzw i),
      fun y hy => ⟨rootColumn y, fun i => Real.sqrt_pos.mpr (hy i), sq_rootColumn hy⟩⟩
  have hi := integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hb.injOn
    (fun t => (Real.sqrt (∏ i, t i))⁻¹ • F (rootColumn t))
  rw [hb.image_eq] at hi
  refine Eq.trans ?_ (Eq.trans h.symm (Eq.trans ?_ hi.symm))
  · apply integral_congr_ae
    filter_upwards [he] with z hz
    have hpos : ∀ i, 0 < (z ^ 2) i := fun i => sq_pos_of_ne_zero (abs_pos.mp (hz i))
    exact (hr _ hpos z rfl).trans (hr _ hpos (a z) (by ext; simp [a])).symm
  · apply setIntegral_congr_fun hs
    intro z hz
    have hp : 0 < ∏ i, z i := prod_pos fun i _ => hz i
    have er : rootColumn (z ^ 2) = z := funext fun i => Real.sqrt_sq (hz i).le
    simp only [hdet, abs_of_pos (mul_pos (show (0:ℝ) < 2^k by positivity) hp),
      Pi.pow_apply, prod_pow, Real.sqrt_sq hp.le, er, smul_smul, mul_inv_cancel_right₀ hp.ne']

/-- A comparison on pairs of real columns whose old and new spectra
are related by squaring. The positive weight on the left compensates
for the density change arising from squaring real entries. -/
theorem integral_real_column_sq {x : Fin k → ℝ} {P : ℝ}
    (hp : 0 < P) (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i)
    {F G : (Fin k → ℝ) → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hFG : ∀ y ∈ columnDomain x P, ∀ v w : Fin k → ℝ,
      columnSquares x P y = v ^ 2 →
      columnSquares (x ^ 2) (P ^ 2) (y ^ 2) = w ^ 2 →
      realColumnWeight x (withProduct P y) • F v =
        Real.sqrt (columnWeight 2 x (withProduct P y)) • G w) :
    (∫ v, F v) = ∫ w, G w := by
  have hn : 0 < (2 : ℕ) := by decide
  have hf := columnSquares_bijOn hx hx0 hp
  have hg := (columnSquares_bijOn (injective_pow_pos hn hx hx0) (fun i => pow_pos (hx0 i) 2)
    (pow_pos hp 2)).comp (pow_bijOn_columnDomain hn hp hx0)
  have h₁ := fun y (hy : y ∈ columnDomain x P) => (sq_rootColumn (hf.mapsTo hy)).symm
  have h₂ := fun y (hy : y ∈ columnDomain x P) => (sq_rootColumn (hg.mapsTo hy)).symm
  rw [integral_rootColumn hF, integral_rootColumn hG]
  · apply integral_columnSquares_pow hn hp hx hx0
    intro y hy
    have hpos := realColumnWeight_pos hx0 hy.1
    have hw := columnWeight_pos hn hx0 hy.1
    have ht : 0 < ∏ i, columnSquares x P y i := prod_pos fun i _ => hf.mapsTo hy i
    apply smul_right_injective ℂ hpos.ne'
    dsimp only
    rw [smul_comm (realColumnWeight _ _), hFG y hy _ _ (h₁ y hy) (h₂ y hy),
      prod_columnSquares_sq hx0 hy.1,
      Real.sqrt_mul (mul_pos (sq_pos_of_pos hpos) hw).le, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hpos.le]
    simp only [smul_smul]
    congr 1
    have hw' := Real.sqrt_pos.mpr hw
    have ht' := Real.sqrt_pos.mpr ht
    field_simp
    rw [Real.sq_sqrt hw.le]
  · intro t ht w hw
    obtain ⟨y, hy, rfl⟩ := hg.surjOn ht
    apply smul_right_injective ℂ (Real.sqrt_pos.mpr (columnWeight_pos hn hx0 hy.1)).ne'
    exact (hFG y hy _ _ (h₁ y hy) hw.symm).symm.trans (hFG y hy _ _ (h₁ y hy) (h₂ y hy))
  · intro t ht v hv
    obtain ⟨y, hy, rfl⟩ := hf.surjOn ht
    apply smul_right_injective ℂ (realColumnWeight_pos hx0 hy.1).ne'
    exact (hFG y hy _ _ hv.symm (h₂ y hy)).trans (hFG y hy _ _ (h₁ y hy) (h₂ y hy)).symm

end Langlands.KazhdanPatterson.KPArchRadial
