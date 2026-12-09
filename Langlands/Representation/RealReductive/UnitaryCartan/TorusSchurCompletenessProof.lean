import Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurCompleteness
import Langlands.Representation.RealReductive.UnitaryCartan.WeylDerivatives
import Langlands.Representation.RankinSelberg.SymmetricAlternantBridge
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! # Schur completeness on the compact torus -/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory Set Filter
open scoped ComplexConjugate NNReal Topology

private abbrev anglePeriod : ℝ := 2 * Real.pi

private instance : Fact (0 < anglePeriod) := ⟨by unfold anglePeriod; positivity⟩

private def angleMonomial {d : Type*} [Fintype d] (k : d → ℤ) (x : d → ℝ) : ℂ :=
  ∏ j, circlePoint (x j) ^ k j

private def rescaleAngleTorus (d : Type*) : (d → AddCircle anglePeriod) ≃ₜ UnitAddTorus d :=
  Homeomorph.piCongrRight fun _ =>
    AddCircle.homeomorphAddCircle anglePeriod 1 (by unfold anglePeriod; positivity) one_ne_zero

private theorem mFourier_rescaleAngleTorus {d : Type*} [Fintype d] (k : d → ℤ) (x : d → ℝ) :
    UnitAddTorus.mFourier k (rescaleAngleTorus d (fun j => (x j : AddCircle anglePeriod))) =
      angleMonomial k x := by
  refine Finset.prod_congr rfl fun j _ => ?_
  change fourier (k j)
    (AddCircle.homeomorphAddCircle anglePeriod 1 _ _ (x j)) = circlePoint (x j) ^ k j
  rw [AddCircle.homeomorphAddCircle_apply_mk, fourier_coe_apply, circlePoint,
    ← Complex.exp_int_mul]
  congr 1
  simp only [Complex.ofReal_one, div_one, mul_one, Complex.ofReal_mul, Complex.ofReal_inv]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hπ]

/-- Bounded continuous tests determine an integrable density. -/
private theorem ae_zero_of_continuous_pairings {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {g : X → ℂ} (hg : Integrable g μ)
    (hzero : ∀ F : C(X, ℂ), (∫ x, g x * F x ∂μ) = 0) : g =ᵐ[μ] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hg
  intro A hA
  let r (m : ℕ) : ℝ := 1 / (m + 1)
  have hr (m : ℕ) : 0 < r m := by dsimp [r]; positivity
  let c (m : ℕ) : C(X, ℂ) :=
    ⟨fun x => ((thickenedIndicator (hr m) A x : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp
        (thickenedIndicator (hr m) A).continuous)⟩
  have hlim : Tendsto (fun m => ∫ x, g x * c m x ∂μ) atTop (𝓝 (∫ x in A, g x ∂μ)) := by
    rw [← integral_indicator hA.measurableSet]
    apply tendsto_integral_of_dominated_convergence (bound := fun x => ‖g x‖)
    · exact fun m => hg.aestronglyMeasurable.mul (c m).continuous.aestronglyMeasurable
    · exact hg.norm
    · intro m
      filter_upwards with x
      rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      change ‖((thickenedIndicator (hr m) A x : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (hr m) A x
    · filter_upwards with x
      have ht := tendsto_pi_nhds.mp
        (thickenedIndicator_tendsto_indicator_closure hr
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) A) x
      rw [hA.closure_eq] at ht
      have hc : Continuous (fun t : ℝ≥0 => ((t : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp NNReal.continuous_coe
      let limit : ℝ≥0 := A.indicator (fun _ => 1) x
      have ht' : Tendsto (fun m => c m x) atTop
          (𝓝 ((limit : ℝ) : ℂ)) :=
        hc.continuousAt.tendsto.comp ht
      have hmul := tendsto_const_nhds (x := g x) |>.mul ht'
      by_cases hx : x ∈ A <;> simpa [limit, hx] using hmul
  exact (by simpa only [hzero, tendsto_const_nhds_iff] using hlim :
    (0 : ℂ) = ∫ x in A, g x ∂μ).symm

/-- Fourier uniqueness for integrable functions with Lebesgue measure on the period box. -/
private theorem ae_zero_of_angleMonomials {d : Type*} [Fintype d] {f : (d → ℝ) → ℂ}
    (hf : IntegrableOn f (Set.univ.pi fun _ => Set.Ico 0 anglePeriod))
    (hzero : ∀ k : d → ℤ, ∫ x in Set.univ.pi (fun _ => Set.Ico 0 anglePeriod),
      f x * conj (angleMonomial k x) = 0) :
    f =ᵐ[volume.restrict (Set.univ.pi fun _ => Set.Ico 0 anglePeriod)] 0 := by
  let μ : Measure (d → ℝ) := volume.restrict (Set.univ.pi fun _ => Set.Ico 0 anglePeriod)
  let T := d → AddCircle anglePeriod
  let q : (d → ℝ) → T := fun x j => x j
  let s : T → (d → ℝ) := fun y j => (AddCircle.equivIoc anglePeriod 0 (y j)).1
  have hμ : μ = volume.restrict (Set.univ.pi fun _ => Set.Ioc 0 anglePeriod) := by
    apply Measure.restrict_congr_set
    rw [volume_pi]
    exact Measure.ae_eq_set_pi fun _ _ => Ico_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm
  have hq : MeasurePreserving q μ volume := by
    rw [hμ, volume_pi, Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ fun _ => by
      simpa only [zero_add] using AddCircle.measurePreserving_mk anglePeriod 0
  have hs₀ : (s ∘ q) =ᵐ[μ] id := by
    rw [hμ]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : d => measurableSet_Ioc)]
      with x hx
    funext j
    have hxj : x j ∈ Set.Ioc 0 (0 + anglePeriod) := by
      simpa only [zero_add] using hx j (Set.mem_univ j)
    exact AddCircle.equivIoc_coe_of_mem (p := anglePeriod) (a := (0 : ℝ)) hxj
  have hs : MeasurePreserving s volume μ := by
    have hsm : Measurable s := measurable_pi_iff.mpr fun j =>
      (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc anglePeriod 0).measurable).comp
        (measurable_pi_apply j)
    refine ⟨hsm, ?_⟩
    rw [← hq.map_eq, Measure.map_map hsm hq.measurable, Measure.map_congr hs₀, Measure.map_id]
  let g : T → ℂ := f ∘ s
  have hg : Integrable g volume := hs.integrable_comp_of_integrable hf
  have hgf : (fun x => g (q x)) =ᵐ[μ] f := hs₀.fun_comp f
  let E := rescaleAngleTorus d
  have hI (F : C(UnitAddTorus d, ℂ)) : Integrable (fun y : T => g y * F (E y)) volume :=
    hg.mul_bdd (F.continuous.comp E.continuous).aestronglyMeasurable
      (ae_of_all _ fun y => F.norm_coe_le_norm (E y))
  let L : C(UnitAddTorus d, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun F => ∫ y, g y * F (E y)
      map_add' := fun F G => by
        simpa only [ContinuousMap.add_apply, mul_add] using integral_add (hI F) (hI G)
      map_smul' := fun c F => by
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (g _),
          integral_const_mul] }
  let P := L.mkContinuous (∫ y, ‖g y‖) fun F => by
    change ‖∫ y, g y * F (E y)‖ ≤ _
    calc
      _ ≤ ∫ y, ‖g y * F (E y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖g y‖ * ‖F‖ := integral_mono (hI F).norm (hg.norm.mul_const _) fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (norm_nonneg _)
      _ = _ := integral_mul_const _ _
  have hspan : Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := d))) ≤
      LinearMap.ker (P : C(UnitAddTorus d, ℂ) →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change (∫ y, g y * UnitAddTorus.mFourier k (E y)) = 0
    calc
      _ = ∫ x, g (q x) * UnitAddTorus.mFourier k (E (q x)) ∂μ := by
        rw [← hq.map_eq]
        apply integral_map hq.measurable.aemeasurable
        rw [hq.map_eq]
        exact (hI _).aestronglyMeasurable
      _ = ∫ x, f x * conj (angleMonomial (-k) x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hgf] with x hx
        rw [hx, ← mFourier_rescaleAngleTorus (-k) x, ← UnitAddTorus.mFourier_neg, neg_neg]
      _ = 0 := hzero (-k)
  have hker := Submodule.topologicalClosure_minimal _ hspan P.isClosed_ker
  rw [UnitAddTorus.span_mFourier_closure_eq_top] at hker
  have hg₀ : g =ᵐ[volume] 0 := ae_zero_of_continuous_pairings hg fun F => by
    let inverse : C(UnitAddTorus d, T) := ⟨E.symm, E.symm.continuous⟩
    have hF : P (F.comp inverse) = 0 := hker Submodule.mem_top
    change (∫ y, g y * F (E.symm (E y))) = 0 at hF
    simpa only [Homeomorph.symm_apply_apply] using hF
  filter_upwards [hq.quasiMeasurePreserving.ae hg₀, hgf] with x hx hxe
  exact hxe.symm.trans hx

private def descendingStaircase {n : ℕ} (a : Fin n) : ℤ :=
  (n : ℤ) - 1 - (a.val : ℤ)

private def powerMatrix {n : ℕ} (k : Fin n → ℤ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r c => z c ^ k r

private def angleAlternant {ι : Type*} [Fintype ι] {n : ℕ}
    (k : ι → Fin n → ℤ) (θ : TorusAngles ι n) : ℂ :=
  ∏ i, (powerMatrix (k i) fun a => circlePoint (θ (i, a))).det

open Langlands.GeneralLinear.Spherical in
private theorem eval_alternantMatrix {n : ℕ} (α : Fin (n + 1) → ℤ) (hα : ∀ a, 0 ≤ α a)
    (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval z (alternantMatrix ℂ α).det =
      (powerMatrix (fun a => α a + descendingStaircase a) z).det := by
  rw [RingHom.map_det]
  congr 1
  ext r c
  have hr := r.isLt
  have hn := hα r
  have he : 0 ≤ α r - (r.val : ℤ) + (n : ℤ) := by omega
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, alternantMatrix, powerMatrix,
    Matrix.of_apply, MvPolynomial.eval_pow, MvPolynomial.eval_X]
  rw [← zpow_natCast, Int.toNat_of_nonneg he]
  congr 1
  unfold descendingStaircase
  omega

open Langlands.GeneralLinear.Spherical in
private theorem schur_mul_baseAlternant_factor {n : ℕ} (lam : Fin (n + 1) → ℤ)
    (hlam : Antitone lam) (z : Fin (n + 1) → ℂ) (hz : ∀ a, z a ≠ 0) :
    ((∏ a, z a) ^ torusLastWeight lam *
        MvPolynomial.eval z (jacobiTrudi ℂ (fun a => lam a - torusLastWeight lam))) *
      (powerMatrix descendingStaircase z).det =
      (powerMatrix (fun a => lam a + descendingStaircase a) z).det := by
  let m := torusLastWeight lam
  let α (a : Fin (n + 1)) := lam a - m
  have hm : m = lam (Fin.last n) := by simp [m, torusLastWeight, Fin.last]
  have hα (a : Fin (n + 1)) : 0 ≤ α a := by
    change 0 ≤ lam a - m
    rw [hm, sub_nonneg]
    exact hlam (Fin.le_last a)
  have h := congrArg (MvPolynomial.eval z) (jacobiTrudi_mul_baseAlternant (R := ℂ) α hα)
  rw [map_mul, eval_alternantMatrix (0 : Fin (n + 1) → ℤ) (by intro a; rfl),
    eval_alternantMatrix _ hα] at h
  simp only [Pi.zero_apply, zero_add] at h
  change ((∏ a, z a) ^ m * MvPolynomial.eval z (jacobiTrudi ℂ α)) * _ = _
  rw [mul_assoc, h, ← Finset.prod_zpow, ← Matrix.det_mul_row]
  congr 1
  ext r c
  simp only [powerMatrix, Matrix.of_apply]
  rw [← zpow_add₀ (hz c)]
  congr 1
  dsimp [α]
  omega

private theorem schur_mul_baseAlternant {ι : Type*} [Fintype ι] {n : ℕ}
    (lam : ι → Fin (n + 1) → ℤ) (hlam : ∀ i, Antitone (lam i))
    (θ : TorusAngles ι (n + 1)) :
    torusSchurValue ι (n + 1) lam θ * angleAlternant (fun _ => descendingStaircase) θ =
      angleAlternant (fun i a => lam i a + descendingStaircase a) θ := by
  unfold torusSchurValue angleAlternant
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    schur_mul_baseAlternant_factor (lam i) (hlam i) _ fun a => Complex.exp_ne_zero _

private theorem angleAlternant_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (k : ι → Fin n → ℤ) (θ : TorusAngles ι n) :
    angleAlternant k θ = ∑ w : UnitaryWeylGroup ι n,
      unitaryWeylSign w * angleMonomial (fun a => k a.1 a.2) (permuteUnitaryAngles w θ) := by
  classical
  unfold angleAlternant
  simp_rw [← Matrix.det_transpose (powerMatrix _ _), Matrix.det_apply',
    Matrix.transpose_apply, powerMatrix, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [unitaryWeylSign, angleMonomial, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  rfl

private theorem angleAlternant_permute_exponents {ι : Type*} [Fintype ι] {n : ℕ}
    (k : ι → Fin n → ℤ) (w : UnitaryWeylGroup ι n) (θ : TorusAngles ι n) :
    angleAlternant (fun i a => k i (w i a)) θ = unitaryWeylSign w * angleAlternant k θ := by
  classical
  unfold angleAlternant unitaryWeylSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    Matrix.det_permute (w i) (powerMatrix (k i) fun a => circlePoint (θ (i, a)))

/-- Sort the exponent rows, then subtract the staircase to obtain a dominant weight. -/
private theorem angleAlternant_eq_mul_schur {ι : Type*} [Fintype ι] {n : ℕ}
    (k : ι → Fin (n + 1) → ℤ) :
    ∃ (c : ℂ) (lam : ι → Fin (n + 1) → ℤ), (∀ i, Antitone (lam i)) ∧
      ∀ θ, angleAlternant k θ =
        angleAlternant (fun _ => descendingStaircase) θ * (c * torusSchurValue ι (n + 1) lam θ) := by
  classical
  by_cases hk : ∀ i, Function.Injective (k i)
  · let w : UnitaryWeylGroup ι (n + 1) := fun i =>
      Tuple.sort (fun a => OrderDual.toDual (k i a))
    have hsorted (i : ι) : StrictAnti fun a => k i (w i a) := by
      have hanti : Antitone fun a => k i (w i a) := by
        intro a b hab
        exact Tuple.monotone_sort (fun c => OrderDual.toDual (k i c)) hab
      exact hanti.strictAnti_of_injective ((hk i).comp (w i).injective)
    let lam (i : ι) (a : Fin (n + 1)) := k i (w i a) - descendingStaircase a
    have hlam (i : ι) : Antitone (lam i) := by
      rw [Fin.antitone_iff_succ_le]
      intro a
      have h := hsorted i a.castSucc_lt_succ
      change k i (w i a.succ) < k i (w i a.castSucc) at h
      simp only [lam, descendingStaircase, Fin.val_succ, Fin.val_castSucc]
      omega
    have hsort : (fun i a => lam i a + descendingStaircase a) = fun i a => k i (w i a) := by
      funext i a
      exact sub_add_cancel _ _
    refine ⟨(unitaryWeylSign w)⁻¹, lam, hlam, fun θ => ?_⟩
    calc
      angleAlternant k θ = (unitaryWeylSign w)⁻¹ * (unitaryWeylSign w * angleAlternant k θ) := by
        rw [← mul_assoc, inv_mul_cancel₀ (unitaryWeylSign_ne_zero w), one_mul]
      _ = (unitaryWeylSign w)⁻¹ * angleAlternant (fun i a => k i (w i a)) θ := by
        rw [angleAlternant_permute_exponents]
      _ = _ := by
        rw [← hsort, ← schur_mul_baseAlternant lam hlam]
        ring
  · push Not at hk
    obtain ⟨i, hi⟩ := hk
    simp only [Function.Injective] at hi
    push Not at hi
    obtain ⟨r, s, hrs, hne⟩ := hi
    have hz (θ : TorusAngles ι (n + 1)) : angleAlternant k θ = 0 := by
      unfold angleAlternant
      refine Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.det_zero_of_row_eq hne ?_)
      funext c
      simp only [powerMatrix, Matrix.of_apply, hrs]
    exact ⟨0, 0, fun _ _ _ _ => le_rfl, fun θ => by simp [hz]⟩

private def shiftedExponents {ι : Type*} {n : ℕ} (k : ι × Fin n → ℤ)
    (w : UnitaryWeylGroup ι n) (i : ι) (a : Fin n) : ℤ :=
  descendingStaircase a + k (i, (w i).symm a)

private theorem angleMonomial_shiftedExponents {ι : Type*} [Fintype ι] {n : ℕ}
    (k : ι × Fin n → ℤ) (v w : UnitaryWeylGroup ι n) (θ : TorusAngles ι n) :
    angleMonomial (fun a => shiftedExponents k w a.1 a.2) (permuteUnitaryAngles v θ) =
      angleMonomial (fun a => descendingStaircase a.2) (permuteUnitaryAngles v θ) *
        angleMonomial k (permuteUnitaryAngles (v * w) θ) := by
  have hcircle (x : ℝ) : circlePoint x ≠ 0 := Complex.exp_ne_zero _
  simp_rw [angleMonomial, shiftedExponents, zpow_add₀ (hcircle _),
    Finset.prod_mul_distrib]
  congr 1
  refine Fintype.prod_equiv (Equiv.prodCongrRight w).symm _ _ ?_
  rintro ⟨i, a⟩
  change circlePoint (θ (i, v i a)) ^ k (i, (w i).symm a) =
    circlePoint (θ (i, v i (w i ((w i).symm a)))) ^ k (i, (w i).symm a)
  rw [Equiv.apply_symm_apply]

/-- Multiplying a Weyl sum of monomials by the base alternant gives a sum of alternants. -/
private theorem sum_shiftedAlternants {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (k : ι × Fin n → ℤ) (θ : TorusAngles ι n) :
    (∑ w : UnitaryWeylGroup ι n, angleAlternant (shiftedExponents k w) θ) =
      angleAlternant (fun _ => descendingStaircase) θ *
        ∑ w : UnitaryWeylGroup ι n, angleMonomial k (permuteUnitaryAngles w θ) := by
  simp_rw [angleAlternant_expansion, angleMonomial_shiftedExponents, ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft v) (fun w => angleMonomial k (permuteUnitaryAngles w θ))

private theorem continuous_circlePoint : Continuous circlePoint :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private theorem continuous_angleMonomial {d : Type*} [Fintype d] (k : d → ℤ) :
    Continuous (angleMonomial k) := by
  apply continuous_finsetProd
  intro j _
  exact (continuous_circlePoint.comp (continuous_apply j)).zpow₀ _
    (fun _ => Or.inl (Complex.exp_ne_zero _))

private theorem norm_angleMonomial {d : Type*} [Fintype d] (k : d → ℤ) (θ : d → ℝ) :
    ‖angleMonomial k θ‖ = 1 := by
  simp only [angleMonomial, Complex.norm_prod, Complex.norm_zpow, circlePoint,
    Complex.norm_exp_ofReal_mul_I, one_zpow, Finset.prod_const_one]

private theorem continuous_torusSchurValue {ι : Type*} [Fintype ι] {n : ℕ}
    (lam : ι → Fin n → ℤ) : Continuous (torusSchurValue ι n lam) := by
  have hz (i : ι) (a : Fin n) : Continuous (fun θ : TorusAngles ι n => circlePoint (θ (i, a))) :=
    continuous_circlePoint.comp (continuous_apply (i, a))
  change Continuous (fun θ => torusSchurValue ι n lam θ)
  unfold torusSchurValue
  refine continuous_finsetProd _ fun i _ => Continuous.mul ?_ ?_
  · exact (continuous_finsetProd _ fun a _ => hz i a).zpow₀ _ fun θ =>
      Or.inl (Finset.prod_ne_zero_iff.mpr fun a _ => Complex.exp_ne_zero _)
  · exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun a => hz i a)

private theorem integrable_mul_conj_torusSchurValue {ι : Type*} [Fintype ι] {n : ℕ}
    {h : TorusAngles ι n → ℂ} (hh : IntegrableOn h (unitaryAngleBox ι n))
    (lam : ι → Fin n → ℤ) :
    IntegrableOn (fun θ => h θ * conj (torusSchurValue ι n lam θ)) (unitaryAngleBox ι n) := by
  have hcompact : IsCompact (Set.univ.pi fun _ : ι × Fin n => Icc 0 anglePeriod) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hcontinuous := continuous_torusSchurValue lam
  obtain ⟨b, hb⟩ := hcompact.bddAbove_image hcontinuous.norm.continuousOn
  refine hh.mul_bdd (c := b) (Complex.continuous_conj.comp hcontinuous).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico) ?_
  intro θ hθ
  rw [Complex.norm_conj]
  exact hb ⟨θ, fun a ha => Ico_subset_Icc_self (hθ a ha), rfl⟩

private def unitaryAnglePermutation {ι : Type*} {n : ℕ} (w : UnitaryWeylGroup ι n) :
    TorusAngles ι n ≃ᵐ TorusAngles ι n :=
  (MeasurableEquiv.piCongrLeft (fun _ : ι × Fin n => ℝ) (Equiv.prodCongrRight w)).symm

private theorem measurePreserving_unitaryAnglePermutation {ι : Type*} [Fintype ι]
    {n : ℕ} (w : UnitaryWeylGroup ι n) :
    MeasurePreserving (unitaryAnglePermutation w)
      (volume.restrict (unitaryAngleBox ι n)) (volume.restrict (unitaryAngleBox ι n)) := by
  simp only [unitaryAngleBox, volume_pi, Measure.restrict_pi_pi, unitaryAnglePermutation]
  exact MeasurePreserving.symm _
    (measurePreserving_piCongrLeft
      (fun _ => (volume : Measure ℝ).restrict (Ico 0 anglePeriod)) (Equiv.prodCongrRight w))

private theorem integral_mul_conj_weyl_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {h : TorusAngles ι n → ℂ} (hh : IntegrableOn h (unitaryAngleBox ι n))
    (hinv : ∀ w θ, h (permuteUnitaryAngles w θ) = h θ) (k : ι × Fin n → ℤ) :
    (∫ θ in unitaryAngleBox ι n,
      h θ * conj (∑ w : UnitaryWeylGroup ι n, angleMonomial k (permuteUnitaryAngles w θ))) =
      (Fintype.card (UnitaryWeylGroup ι n) : ℂ) *
        ∫ θ in unitaryAngleBox ι n, h θ * conj (angleMonomial k θ) := by
  let μ : Measure (TorusAngles ι n) := volume.restrict (unitaryAngleBox ι n)
  let F (θ : TorusAngles ι n) := h θ * conj (angleMonomial k θ)
  have hF : Integrable F μ := hh.mul_bdd (c := 1)
    (Complex.continuous_conj.comp (continuous_angleMonomial _)).aestronglyMeasurable
    (ae_of_all _ fun θ => by simp [norm_angleMonomial])
  have hsum (θ : TorusAngles ι n) :
      h θ * conj (∑ w : UnitaryWeylGroup ι n, angleMonomial k (permuteUnitaryAngles w θ)) =
        ∑ w : UnitaryWeylGroup ι n, F (unitaryAnglePermutation w θ) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    change h θ * conj (angleMonomial k (permuteUnitaryAngles w θ)) =
      h (permuteUnitaryAngles w θ) * conj (angleMonomial k (permuteUnitaryAngles w θ))
    rw [hinv]
  change (∫ θ, _ ∂μ) =
    (Fintype.card (UnitaryWeylGroup ι n) : ℂ) * ∫ θ, F θ ∂μ
  simp_rw [hsum]
  rw [integral_finsetSum (μ := μ)
    (f := fun w θ => F (unitaryAnglePermutation w θ)) Finset.univ (fun w _ =>
    (measurePreserving_unitaryAnglePermutation w).integrable_comp_of_integrable hF)]
  have hI (w : UnitaryWeylGroup ι n) :
      (∫ θ, F (unitaryAnglePermutation w θ) ∂μ) = ∫ θ, F θ ∂μ :=
    (measurePreserving_unitaryAnglePermutation w).integral_comp' F
  simp_rw [hI, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem circlePoint_injOn_period : Set.InjOn circlePoint (Ico 0 anglePeriod) := by
  intro x hx y hy hxy
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := anglePeriod) (a := 0)
    (by simpa only [zero_add] using hx) (by simpa only [zero_add] using hy)).mp
  apply AddCircle.homeomorphCircle'.injective
  simp only [AddCircle.homeomorphCircle'_apply_mk]
  exact Subtype.ext hxy

private theorem ae_distinct_coordinates {d : Type*} [Fintype d] {j l : d} (hjl : j ≠ l) :
    ∀ᵐ θ : d → ℝ ∂volume, θ j ≠ θ l := by
  classical
  let L : (d → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) j - LinearMap.proj l
  have hL : L.ker ≠ ⊤ := by
    intro he
    have hm : Pi.single j (1 : ℝ) ∈ L.ker := by
      rw [he]
      exact Submodule.mem_top
    have hz := LinearMap.mem_ker.mp hm
    simp [L, Pi.single_eq_of_ne hjl.symm] at hz
  have hker : {θ : d → ℝ | ¬ θ j ≠ θ l} = (L.ker : Set (d → ℝ)) := by
    ext θ
    simp [L, sub_eq_zero]
  rw [ae_iff, hker]
  exact Measure.addHaar_submodule volume L.ker hL

private theorem det_base_powerMatrix_ne_zero {n : ℕ} (z : Fin (n + 1) → ℂ)
    (hz : Function.Injective z) : (powerMatrix descendingStaircase z).det ≠ 0 := by
  have hmat : powerMatrix descendingStaircase z =
      (Matrix.vandermonde z).transpose.submatrix Fin.revPerm id := by
    ext r c
    simp only [powerMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, id_eq, ← zpow_natCast]
    congr 1
    have hr := r.isLt
    change (↑(n + 1) : ℤ) - 1 - (r.val : ℤ) = ((r.rev).val : ℤ)
    rw [Fin.val_rev]
    omega
  rw [hmat, Matrix.det_permute, Matrix.det_transpose]
  exact mul_ne_zero
    (((Equiv.Perm.sign Fin.revPerm).isUnit.map (Int.castRingHom ℂ)).ne_zero)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hz)

/-- The collision hyperplanes are null, so the base alternant can be cancelled almost everywhere. -/
private theorem baseAlternant_ne_zero_ae (ι : Type*) [Fintype ι] (n : ℕ) :
    ∀ᵐ θ ∂volume.restrict (unitaryAngleBox ι (n + 1)),
      angleAlternant (fun _ => descendingStaircase) θ ≠ 0 := by
  have hbox := ae_restrict_mem (μ := (volume : Measure (TorusAngles ι (n + 1))))
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico (a := (0 : ℝ)) (b := anglePeriod))
  have hregular : ∀ᵐ θ : TorusAngles ι (n + 1) ∂volume,
      ∀ (i : ι) (a b : Fin (n + 1)), a ≠ b → θ (i, a) ≠ θ (i, b) := by
    simp only [Filter.eventually_all]
    intro i a b hab
    exact ae_distinct_coordinates (j := (i, a)) (l := (i, b)) (by simpa using hab)
  filter_upwards [hbox, ae_restrict_of_ae hregular] with θ hθ hd
  unfold angleAlternant
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply det_base_powerMatrix_ne_zero
  intro a b hab
  by_contra hne
  exact hd i a b hne
    (circlePoint_injOn_period (hθ _ (Set.mem_univ _)) (hθ _ (Set.mem_univ _)) hab)

/-- The Schur pairings determine an integrable Weyl-invariant density on the period box. -/
theorem torusSchurCompleteness (ι : Type*) [Fintype ι] (n : ℕ) :
    TorusSchurCompletenessStatement ι n := by
  classical
  intro h hh hinv hzero
  cases n with
  | zero =>
    apply ae_zero_of_angleMonomials hh
    intro k
    simpa [unitaryAngleBox, anglePeriod, angleMonomial, torusSchurValue,
      Langlands.GeneralLinear.Spherical.jacobiTrudi, Matrix.det_isEmpty] using
      hzero (0 : ι → Fin 0 → ℤ) (fun _ _ _ _ => le_rfl)
  | succ n =>
    apply ae_zero_of_angleMonomials hh
    intro k
    let μ : Measure (TorusAngles ι (n + 1)) := volume.restrict (unitaryAngleBox ι (n + 1))
    choose c lam hLam hEq using fun w : UnitaryWeylGroup ι (n + 1) =>
      angleAlternant_eq_mul_schur (shiftedExponents k w)
    let S (w : UnitaryWeylGroup ι (n + 1)) := torusSchurValue ι (n + 1) (lam w)
    have hsum : ∀ᵐ θ ∂μ,
        (∑ w : UnitaryWeylGroup ι (n + 1), angleMonomial k (permuteUnitaryAngles w θ)) =
          ∑ w, c w * S w θ := by
      filter_upwards [baseAlternant_ne_zero_ae ι n] with θ hD
      apply mul_left_cancel₀ hD
      rw [← sum_shiftedAlternants k θ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => hEq w θ
    have hS (w : UnitaryWeylGroup ι (n + 1)) :
        Integrable (fun θ => h θ * (conj (c w) * conj (S w θ))) μ := by
      simpa only [mul_left_comm (h _)] using
        (integrable_mul_conj_torusSchurValue hh (lam w)).const_mul (conj (c w))
    have hSchur : (∫ θ, h θ * conj (∑ w, c w * S w θ) ∂μ) = 0 := by
      simp only [map_sum, map_mul, Finset.mul_sum]
      rw [integral_finsetSum _ (fun w _ => hS w)]
      refine Finset.sum_eq_zero fun w _ => ?_
      simp_rw [mul_left_comm (h _), integral_const_mul]
      exact mul_eq_zero_of_right _ (hzero (lam w) (hLam w))
    have hW : (∫ θ, h θ *
        conj (∑ w : UnitaryWeylGroup ι (n + 1), angleMonomial k (permuteUnitaryAngles w θ)) ∂μ)
        = 0 := (integral_congr_ae (hsum.mono fun θ hθ => by rw [hθ])).trans hSchur
    have hz := (integral_mul_conj_weyl_sum hh hinv k).symm.trans hW
    have hcard : (Fintype.card (UnitaryWeylGroup ι (n + 1)) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp hz).resolve_left hcard

end Langlands.RealReductive
