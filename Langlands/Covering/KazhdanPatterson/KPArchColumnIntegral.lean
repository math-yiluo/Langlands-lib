import Langlands.Covering.KazhdanPatterson.KPArchRankOneSpectrum

/-! # Power comparison of column integrals -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Finset MeasureTheory

variable {k n : ℕ}

theorem measurableSet_columnDomain (x : Fin k → ℝ) (P : ℝ) :
    MeasurableSet (columnDomain x P) := by
  have hm (i) : Measurable (fun y : Fin k → ℝ => withProduct P y i) := by
    cases i using Fin.cases
    · simp only [withProduct_zero]
      fun_prop
    · simp only [withProduct_succ]
      fun_prop
  have ht (i) : Measurable (fun y : Fin k → ℝ => columnSquares x P y i) := by
    simp only [columnSquares, withProduct_zero]
    fun_prop
  unfold columnDomain
  rw [Set.ofPred_and, Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hm i)
  · change MeasurableSet {y | ∀ i j, i < j → withProduct P y i < withProduct P y j}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (hm i) (hm j)
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (ht i)

/-- The change of column volume under powering, expressed in spectral variables. -/
def columnWeight (n : ℕ) (x : Fin k → ℝ) (u : Fin (k+1) → ℝ) : ℝ :=
  (n : ℝ) ^ k * powerWeight n u / powerWeight n x

private theorem columnSquares_pow_pos_iff (hn : 0 < n) {x y : Fin k → ℝ} {P : ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < withProduct P y j) (i : Fin k) :
    0 < columnSquares (x ^ n) (P ^ n) (y ^ n) i ↔ 0 < columnSquares x P y i := by
  let a := ∏ j, powerDiff n (x i) (withProduct P y j)
  let b := ∏ j ∈ univ.erase i, powerDiff n (x i) (x j)
  have ha : 0 < a := prod_pos fun _ _ => powerDiff_pos hn (hx i) (hy _)
  have hb : 0 < b := prod_pos fun _ _ => powerDiff_pos hn (hx i) (hx _)
  have he : columnSquares (x ^ n) (P ^ n) (y ^ n) i =
      (a / (x i ^ (n-1) * b)) * columnSquares x P y i := by
    have hf : x i ^ n = x i ^ (n-1) * x i := by rw [← pow_succ, Nat.sub_add_cancel hn]
    unfold a b
    rw [Fin.prod_univ_succ]
    simp only [columnSquares, nodeFactor, withProduct_pow, Pi.pow_apply,
      withProduct_succ, ← powerDiff_mul, prod_mul_distrib]
    rw [hf]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [he, mul_pos_iff_of_pos_left (div_pos ha (mul_pos (pow_pos (hx i) _) hb))]

theorem columnDomain_pow_iff (hn : 0 < n) {x y : Fin k → ℝ} {P : ℝ}
    (hp : 0 < P) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    y ^ n ∈ columnDomain (x ^ n) (P ^ n) ↔ y ∈ columnDomain x P := by
  have hw : ∀ j, 0 < withProduct P y j := by
    intro j
    cases j using Fin.cases
    · rw [withProduct_zero]
      exact div_pos hp (prod_pos fun _ _ => hy _)
    · rw [withProduct_succ]
      exact hy _
  have hm : StrictMono (withProduct P y ^ n) ↔ StrictMono (withProduct P y) := by
    simp only [StrictMono, Pi.pow_apply, pow_lt_pow_iff_left₀ (hw _).le (hw _).le hn.ne']
  simp only [columnDomain, Set.mem_ofPred_eq, withProduct_pow, hm,
    columnSquares_pow_pos_iff hn hx hw]
  exact and_congr (iff_of_true (fun i => pow_pos (hw i) n) hw) Iff.rfl

theorem pow_bijOn_columnDomain (hn : 0 < n) {x : Fin k → ℝ} {P : ℝ}
    (hp : 0 < P) (hx : ∀ i, 0 < x i) :
    Set.BijOn (fun y : Fin k → ℝ => y ^ n) (columnDomain x P)
      (columnDomain (x ^ n) (P ^ n)) := by
  refine ⟨fun y hy => (columnDomain_pow_iff hn hp hx (columnDomain_pos hy)).mpr hy, ?_, ?_⟩
  · intro y hy w hw he
    ext i
    exact (pow_left_inj₀ (columnDomain_pos hy i).le (columnDomain_pos hw i).le hn.ne').mp
      (congrFun he i)
  · intro w hw
    let y := fun i => w i ^ ((n : ℝ)⁻¹)
    have hy (i) : 0 < y i := Real.rpow_pos_of_pos (columnDomain_pos hw i) _
    have he : y ^ n = w := funext fun i => Real.rpow_inv_natCast_pow (columnDomain_pos hw i).le hn.ne'
    exact ⟨y, (columnDomain_pow_iff hn hp hx hy).mp (he.symm ▸ hw), he⟩

/-- Comparison on the positive orthant. The two integrands are only compared at
columns obtained from the same free spectral variables, before and after powering. -/
theorem integral_columnSquares_pow (hn : 0 < n) {x : Fin k → ℝ} {P : ℝ}
    (hp : 0 < P) (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i)
    (F G : (Fin k → ℝ) → ℂ)
    (hFG : ∀ y ∈ columnDomain x P, F (columnSquares x P y) =
      columnWeight n x (withProduct P y) • G (columnSquares (x ^ n) (P ^ n) (y ^ n))) :
    ∫ t in {t | ∀ i, 0 < t i}, F t = ∫ t in {t | ∀ i, 0 < t i}, G t := by
  let f := columnSquares x P
  let g := columnSquares (x ^ n) (P ^ n) ∘ fun y : Fin k → ℝ => y ^ n
  have hf := columnSquares_bijOn hx hx0 hp
  have hg := (columnSquares_bijOn (injective_pow_pos hn hx hx0) (fun i => pow_pos (hx0 i) n)
    (pow_pos hp n)).comp (pow_bijOn_columnDomain hn hp hx0)
  have hd (y) (hy : y ∈ columnDomain x P) := columnSquares_pow_jacobian hn hp hx hx0
    (columnDomain_injective hy) (columnDomain_pos hy)
  have hf' (y) (hy : y ∈ columnDomain x P) : HasFDerivWithinAt f (fderiv ℝ f y) (columnDomain x P) y :=
    (columnSquares_jacobian P hx (fun i => (hx0 i).ne') (columnDomain_injective hy)
      (fun j => (columnDomain_pos hy j).ne')).1.hasFDerivAt.hasFDerivWithinAt
  have hg' (y) (hy : y ∈ columnDomain x P) : HasFDerivWithinAt g (fderiv ℝ g y) (columnDomain x P) y :=
    (hd y hy).1.hasFDerivAt.hasFDerivWithinAt
  have hs := measurableSet_columnDomain x P
  have h₁ := integral_image_eq_integral_abs_det_fderiv_smul volume hs hf' hf.injOn F
  have h₂ := integral_image_eq_integral_abs_det_fderiv_smul volume hs hg' hg.injOn G
  rw [show f '' _ = _ from hf.image_eq] at h₁
  rw [show g '' _ = _ from hg.image_eq] at h₂
  rw [h₁, h₂]
  apply setIntegral_congr_fun hs
  intro y hy
  dsimp only [f, g, Function.comp_apply]
  rw [hFG y hy, (hd y hy).2, smul_smul, mul_comm, columnWeight]

open scoped ENNReal

private theorem map_normSq_volume :
    Measure.map Complex.normSq volume =
      ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  let μ := Measure.map Complex.normSq volume
  let ν := ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Set.Ioi 0)
  have hμ (a : ℝ) : μ (Set.Iic a) = ENNReal.ofReal a * ENNReal.ofReal Real.pi := by
    unfold μ
    rw [Measure.map_apply Complex.continuous_normSq.measurable measurableSet_Iic]
    by_cases ha : 0 ≤ a
    · have hd : Complex.normSq ⁻¹' Set.Iic a = Metric.closedBall 0 (Real.sqrt a) := by
        ext z
        rw [Metric.mem_closedBall, dist_zero_right]
        change Complex.normSq z ≤ a ↔ ‖z‖ ≤ Real.sqrt a
        rw [Complex.normSq_eq_norm_sq, ← sq_le_sq₀ (norm_nonneg z) (Real.sqrt_nonneg a),
          Real.sq_sqrt ha]
      rw [hd, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg a), Real.sq_sqrt ha]
      simp [← NNReal.coe_real_pi]
    · have he : Complex.normSq ⁻¹' Set.Iic a = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z hz => ha ((Complex.normSq_nonneg z).trans hz)
      simp [he, ENNReal.ofReal_eq_zero.mpr (le_of_not_ge ha)]
  have he (a : ℝ) : μ (Set.Iic a) = ν (Set.Iic a) := by
    unfold ν
    rw [hμ, Measure.smul_apply, Measure.restrict_apply measurableSet_Iic,
      show Set.Iic a ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 a by ext; simp [and_comm], Real.volume_Ioc]
    simp [mul_comm]
  have hfin (a : ℝ) : μ (Set.Iic a) ≠ ∞ := by
    rw [hμ]
    finiteness
  refine Measure.ext_of_Ioc' μ ν (fun a b _ => ?_) (fun a b hab => ?_)
  · exact ne_top_of_le_ne_top (hfin b) (measure_mono Set.Ioc_subset_Iic_self)
  · rw [← Set.Iic_sdiff_Iic,
      measure_sdiff (μ := μ) (Set.Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (hfin a),
      measure_sdiff (μ := ν) (Set.Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
        (by rw [← he]; exact hfin a), he, he]

/-- The squared moduli of complex coordinates carry product Lebesgue measure to
the positive orthant, with a factor of `π` per coordinate. -/
theorem map_column_normSq_volume (k : ℕ) :
    Measure.map (fun z : Fin k → ℂ => fun i => Complex.normSq (z i)) volume =
      ENNReal.ofReal Real.pi ^ k •
        (volume : Measure (Fin k → ℝ)).restrict {t | ∀ i, 0 < t i} := by
  have : SigmaFinite (ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
    rw [show ENNReal.ofReal Real.pi = (NNReal.pi : ℝ≥0∞) by simp [← NNReal.coe_real_pi],
      Measure.coe_nnreal_smul]
    infer_instance
  have : SigmaFinite (Measure.map Complex.normSq volume) := by
    rw [map_normSq_volume]
    infer_instance
  rw [volume_pi, volume_pi,
    show {t : Fin k → ℝ | ∀ i, 0 < t i} = Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)) by
      ext; simp, Measure.restrict_pi_pi,
    Measure.pi_map_pi (fun _ => Complex.continuous_normSq.measurable.aemeasurable)]
  simp only [map_normSq_volume]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, Measure.pi_pi]
  simp [Finset.prod_mul_distrib]

private def sqrtColumn (t : Fin k → ℝ) (i : Fin k) : ℂ := Real.sqrt (t i)

private theorem normSq_sqrtColumn {t : Fin k → ℝ} (ht : ∀ i, 0 < t i) (i) :
    Complex.normSq (sqrtColumn t i) = t i := by
  rw [sqrtColumn, Complex.normSq_ofReal, Real.mul_self_sqrt (ht i).le]

private theorem integral_sqrtColumn {F : (Fin k → ℂ) → ℂ} (hF : Measurable F)
    (hr : ∀ t : Fin k → ℝ, (∀ i, 0 < t i) → ∀ v,
      (fun i => Complex.normSq (v i)) = t → F v = F (sqrtColumn t)) :
    (∫ v, F v) = (ENNReal.ofReal Real.pi ^ k).toReal •
      ∫ t in {t | ∀ i, 0 < t i}, F (sqrtColumn t) := by
  let f := fun z : Fin k → ℂ => fun i => Complex.normSq (z i)
  have hf : Measurable f :=
    Measurable.of_eval fun i => Complex.continuous_normSq.measurable.comp (measurable_pi_apply i)
  have hs : Measurable (sqrtColumn (k := k)) := by unfold sqrtColumn; fun_prop
  have ha : ∀ᵐ z ∂volume, ∀ i, 0 < f z i := by
    apply ae_of_ae_map hf.aemeasurable (p := fun t => ∀ i, 0 < t i)
    rw [show Measure.map f volume = _ from map_column_normSq_volume k]
    apply Measure.ae_smul_measure
    apply ae_restrict_mem
    change MeasurableSet {t : Fin k → ℝ | ∀ i, 0 < t i}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have h := integral_map (μ := volume) hf.aemeasurable (hF.comp hs).aestronglyMeasurable
  rw [show Measure.map f volume = _ from map_column_normSq_volume k, integral_smul_measure] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards [ha] with z hz
  exact hr _ hz z rfl

theorem columnWeight_pos (hn : 0 < n) {x : Fin k → ℝ} {u : Fin (k+1) → ℝ}
    (hx : ∀ i, 0 < x i) (hu : ∀ j, 0 < u j) : 0 < columnWeight n x u :=
  div_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hn) _) (powerWeight_pos hn hu))
    (powerWeight_pos hn hx)

/-- The complex-column change of variables. Pointwise comparison on all pairs of
fibres implies phase invariance away from the coordinate hyperplanes. -/
theorem integral_complex_column_pow (hn : 0 < n) {x : Fin k → ℝ} {P : ℝ}
    (hp : 0 < P) (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i)
    {F G : (Fin k → ℂ) → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hFG : ∀ y ∈ columnDomain x P, ∀ v w : Fin k → ℂ,
      columnSquares x P y = (fun i => Complex.normSq (v i)) →
      columnSquares (x ^ n) (P ^ n) (y ^ n) = (fun i => Complex.normSq (w i)) →
      F v = columnWeight n x (withProduct P y) • G w) :
    (∫ v, F v) = ∫ w, G w := by
  have hf := columnSquares_bijOn hx hx0 hp
  have hg := (columnSquares_bijOn (injective_pow_pos hn hx hx0) (fun i => pow_pos (hx0 i) n)
    (pow_pos hp n)).comp (pow_bijOn_columnDomain hn hp hx0)
  have h₁ := fun y (hy : y ∈ columnDomain x P) => (funext (normSq_sqrtColumn (hf.mapsTo hy))).symm
  have h₂ := fun y (hy : y ∈ columnDomain x P) => (funext (normSq_sqrtColumn (hg.mapsTo hy))).symm
  rw [integral_sqrtColumn hF, integral_sqrtColumn hG]
  · apply congrArg (_ • ·)
    exact integral_columnSquares_pow hn hp hx hx0 (fun t => F (sqrtColumn t))
      (fun t => G (sqrtColumn t)) (fun y hy => hFG y hy _ _ (h₁ y hy) (h₂ y hy))
  · intro t ht w hw
    obtain ⟨y, hy, rfl⟩ := hg.surjOn ht
    apply smul_right_injective ℂ (columnWeight_pos hn hx0 hy.1).ne'
    exact (hFG y hy _ _ (h₁ y hy) hw.symm).symm.trans (hFG y hy _ _ (h₁ y hy) (h₂ y hy))
  · intro t ht v hv
    obtain ⟨y, hy, rfl⟩ := hf.surjOn ht
    exact (hFG y hy _ _ hv.symm (h₂ y hy)).trans (hFG y hy _ _ (h₁ y hy) (h₂ y hy)).symm

open Matrix
open scoped ComplexOrder

theorem gramUpdate_isHermitian (d : Fin k → ℝ) (z : Fin k → ℂ) :
    (gramUpdate d z).IsHermitian :=
  (isHermitian_diagonal_iff.mpr (fun i => by simp [isSelfAdjoint_iff])).add
    (posSemidef_vecMulVec_self_star z).isHermitian

/-- Ordered singular squares after adding a column with diagonal coordinate `a`
and off-diagonal coordinates `v` in the old eigenbasis. -/
def columnSpectrum (x : Fin k → ℝ) (a : ℂ) (v : Fin k → ℂ) : Fin (k+1) → ℝ :=
  orderedSpectrum (gramUpdate_isHermitian (Fin.cons 0 x) (Fin.cons a v))

theorem columnSpectrum_eq {x y : Fin k → ℝ} {v : Fin k → ℂ} {a : ℂ} {P : ℝ}
    (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i) (ha : a ≠ 0)
    (hp : P = Complex.normSq a * ∏ i, x i) (hy : y ∈ columnDomain x P)
    (hv : columnSquares x P y = fun i => Complex.normSq (v i)) :
    columnSpectrum x a v = withProduct P y := by
  apply gramUpdate_orderedSpectrum hx hx0 _ _ _ hy
  · simpa using hv
  · intro i
    cases i using Fin.cases with
    | zero => simpa using ha
    | succ i =>
      rw [Fin.cons_succ]
      apply Complex.normSq_pos.mp
      simpa only [hv] using hy.2.2 i
  · simpa using hp

/-- It suffices to compare integrands on simple positive spectra related by
powering. No assumption on the repeated spectrum locus is required. -/
theorem integral_columnSpectrum_pow (hn : 0 < n) {x : Fin k → ℝ} {a : ℂ}
    (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i) (ha : a ≠ 0)
    {F G : (Fin k → ℂ) → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hFG : ∀ v w : Fin k → ℂ, ∀ u : Fin (k+1) → ℝ, StrictMono u → (∀ i, 0 < u i) →
      columnSpectrum x a v = u → columnSpectrum (x ^ n) (a ^ n) w = u ^ n →
      F v = columnWeight n x u • G w) :
    (∫ v, F v) = ∫ w, G w := by
  have hp : 0 < Complex.normSq a * ∏ i, x i :=
    mul_pos (Complex.normSq_pos.mpr ha) (prod_pos fun _ _ => hx0 _)
  apply integral_complex_column_pow hn hp hx hx0 hF hG
  intro y hy v w hv hw
  refine hFG v w _ hy.2.1 hy.1 (columnSpectrum_eq hx hx0 ha rfl hy hv) ?_
  rw [← withProduct_pow]
  exact columnSpectrum_eq (injective_pow_pos hn hx hx0) (fun i => pow_pos (hx0 i) n)
    (pow_ne_zero _ ha) (by simp only [map_pow, mul_pow, Pi.pow_apply, Finset.prod_pow])
    ((pow_bijOn_columnDomain hn hp hx0).mapsTo hy) hw

end Langlands.KazhdanPatterson.KPArchRadial
