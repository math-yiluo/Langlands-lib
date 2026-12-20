import Langlands.Endoscopy.Weighted.PolynomialMoments

/-! # Uniform negative moments on compact sets by reciprocal lines -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open MeasureTheory Metric Polynomial Set TopologicalSpace
open scoped ENNReal

universe u

/-- Reflect the affine restriction at the degree bound, even when the affine
restriction has smaller degree. -/
theorem reciprocalLine : ReciprocalLineStatement.{u} := by
  classical
  intro F _ ι _ d p hp y hy x
  let l (i : ι) : F[X] := C (y i) + X * C (x i)
  let r := MvPolynomial.eval₂Hom C l p
  have heval (t : F) : r.eval t = MvPolynomial.eval (y + t • x) p := by
    have h : (evalRingHom t).comp (MvPolynomial.eval₂Hom C l) = MvPolynomial.eval (y + t • x) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp
      · intro i
        simp [l]
        exact mul_comm _ _
    exact DFunLike.congr_fun h p
  have hl (i : ι) : (l i).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) (natDegree_mul_le.trans (by simp))
  have hr : r.natDegree ≤ d := by
    have hsum : r = ∑ e ∈ p.support, C (p.coeff e) * ∏ i ∈ e.support, (l i) ^ e i :=
      MvPolynomial.eval₂_eq C l p
    rw [hsum]
    apply natDegree_sum_le_of_forall_le
    intro e he
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    refine le_trans ?_ ((MvPolynomial.le_totalDegree he).trans hp)
    exact Finset.sum_le_sum fun i _ => by simpa using natDegree_pow_le_of_le (e i) (hl i)
  have hcoeff : (reflect d r).coeff d = MvPolynomial.eval y p := by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, heval,
      zero_smul, add_zero]
  have hdeg : (reflect d r).natDegree = d :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_reflect_le.trans (max_le le_rfl hr))
      (hcoeff.trans_ne hy)
  refine ⟨reflect d r, hdeg, by rw [leadingCoeff, hdeg, hcoeff], ?_⟩
  intro s hs
  let _ := invertibleOfNonzero hs
  have h := eval₂_reflect_mul_pow (RingHom.id F) s d (reflect d r) hdeg.le
  rw [invOf_eq_inv, reflect_reflect, eval₂_id, eval₂_id, heval, mul_comm] at h
  exact h.symm

variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
  [MeasurableSpace F] [BorelSpace F]
  {ι : Type} [Fintype ι] [MeasurableSpace (ι → F)] [BorelSpace (ι → F)]

private theorem unitSphere_compact (F : Type u) [NontriviallyNormedField F] [ProperSpace F] :
    IsCompact {s : F | ‖s‖ = 1} := by
  simpa only [sphere, dist_zero_right] using isCompact_sphere (0 : F) 1

omit [ProperSpace F] [BorelSpace F] in
private theorem unitSphere_measure_ne_zero (ν : Measure F) [ν.IsAddHaarMeasure] :
    ν {s : F | ‖s‖ = 1} ≠ 0 := by
  have ho : IsOpen {s : F | ‖s‖ = 1} := by
    simpa only [sphere, dist_zero_right] using IsUltrametricDist.isOpen_sphere (0 : F) one_ne_zero
  exact ho.measure_ne_zero ν ⟨1, norm_one⟩

omit [MeasurableSpace F] [BorelSpace F] [IsUltrametricDist F] in
/-- The scalar part preserves the closed unit ball, so the transported
additive Haar measure has the same normalization. -/
private theorem measurePreserving_radial (μ : Measure (ι → F)) [μ.IsAddHaarMeasure]
    (y : ι → F) (s : F) (hs : ‖s‖ = 1) :
    MeasurePreserving (fun x => y + s⁻¹ • x) μ μ := by
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)
  let e := (LinearEquiv.smulOfNeZero F (ι → F) s⁻¹ (inv_ne_zero hs0)).toAddEquiv
  have he : Continuous e := continuous_const.smul continuous_id
  have he' : Continuous e.symm := continuous_const.smul continuous_id
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ he he'
  let B : PositiveCompacts (ι → F) :=
    ⟨⟨closedBall 0 1, isCompact_closedBall _ _⟩,
      ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩⟩
  have hB : e ⁻¹' (B : Set (ι → F)) = B := by
    ext x
    change s⁻¹ • x ∈ closedBall (0 : ι → F) 1 ↔ x ∈ closedBall (0 : ι → F) 1
    simp only [mem_closedBall, dist_zero_right, norm_smul, norm_inv, hs, inv_one, one_mul]
  have hmap : μ.map e = μ := by
    calc
      _ = (μ.map e) B • Measure.addHaarMeasure B := Measure.addHaarMeasure_unique _ B
      _ = μ B • Measure.addHaarMeasure B := by
        rw [Measure.map_apply he.measurable B.isCompact.isClosed.measurableSet, hB]
      _ = μ := (Measure.addHaarMeasure_unique μ B).symm
  have hpres : MeasurePreserving e μ μ := ⟨he.measurable, hmap⟩
  exact (measurePreserving_add_left μ y).comp hpres

omit [IsUltrametricDist F] in
private theorem measurable_radial (y : ι → F) :
    Measurable (fun z : (ι → F) × F => y + z.2⁻¹ • z.1) :=
  measurable_const.add (measurable_snd.inv.smul measurable_fst)

/-- Average directions over a compact set containing all inverse images of
`K` under the affine maps, for every center in `K` and every unit scalar. -/
theorem radialAverage : RadialAverageStatement.{u} := by
  intro F _ _ _ _ _ ι _ _ _ ν _ μ _ K hK
  let S := {s : F | ‖s‖ = 1}
  have hS : IsCompact S := unitSphere_compact F
  have hS0 : ν S ≠ 0 := unitSphere_measure_ne_zero ν
  let D := (fun z : F × (ι → F) × (ι → F) => z.1 • (z.2.1 - z.2.2)) '' (S ×ˢ K ×ˢ K)
  have hD : IsCompact D := (hS.prod (hK.prod hK)).image
    (continuous_fst.smul ((continuous_fst.comp continuous_snd).sub
      (continuous_snd.comp continuous_snd)))
  refine ⟨μ D / ν S, ENNReal.div_lt_top hD.measure_ne_top hS0, ?_⟩
  intro y hy M f hf hline
  have htrans (s : F) (hs : s ∈ S) :
      (∫⁻ z in K, f z ∂μ) ≤ ∫⁻ x in D, f (y + s⁻¹ • x) ∂μ := by
    have hs0 : s ≠ 0 := norm_ne_zero_iff.mp ((show ‖s‖ = 1 from hs).trans_ne one_ne_zero)
    have hsub : (fun x => y + s⁻¹ • x) ⁻¹' K ⊆ D := by
      intro x hx
      refine ⟨(s, y + s⁻¹ • x, y), ⟨hs, hx, hy⟩, ?_⟩
      simp only [add_sub_cancel_left, smul_inv_smul₀ hs0]
    have hT := measurePreserving_radial μ y s hs
    rw [← hT.setLIntegral_comp_preimage hK.isClosed.measurableSet hf]
    exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  have hmeas : Measurable (fun z : (ι → F) × F => f (y + z.2⁻¹ • z.1)) :=
    hf.comp (measurable_radial y)
  calc
    (∫⁻ z in K, f z ∂μ) ≤ (M * μ D) / ν S := by
      apply (ENNReal.le_div_iff_mul_le (.inl hS0) (.inl hS.measure_ne_top)).mpr
      calc
        _ = ∫⁻ _ in S, (∫⁻ z in K, f z ∂μ) ∂ν := (setLIntegral_const S _).symm
        _ ≤ ∫⁻ s in S, ∫⁻ x in D, f (y + s⁻¹ • x) ∂μ ∂ν := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with s hs using htrans s hs
        _ = ∫⁻ x in D, ∫⁻ s in S, f (y + s⁻¹ • x) ∂ν ∂μ :=
          (lintegral_lintegral_swap hmeas.aemeasurable).symm
        _ ≤ ∫⁻ _ in D, M ∂μ := lintegral_mono hline
        _ = M * μ D := setLIntegral_const _ _
    _ = _ := by rw [mul_div_assoc, mul_comm]

/-- Finite roots on each line give almost-everywhere nonvanishing on the
whole space after interchanging the two almost-everywhere quantifiers. -/
private theorem ae_ne_zero_of_value (ν : Measure F) [ν.IsAddHaarMeasure]
    (μ : Measure (ι → F)) [μ.IsAddHaarMeasure] (p : MvPolynomial ι F)
    (y : ι → F) (hy : MvPolynomial.eval y p ≠ 0) :
    ∀ᵐ z ∂μ, MvPolynomial.eval z p ≠ 0 := by
  let S := {s : F | ‖s‖ = 1}
  have hSm : MeasurableSet S := (unitSphere_compact F).isClosed.measurableSet
  have hx (x : ι → F) : ∀ᵐ s ∂ν.restrict S, MvPolynomial.eval (y + s⁻¹ • x) p ≠ 0 := by
    obtain ⟨q, _, hq, he⟩ := reciprocalLine F ι p.totalDegree p le_rfl y hy x
    have hn : q ≠ 0 := leadingCoeff_ne_zero.mp (hq.trans_ne hy)
    have hroot : ∀ᵐ s ∂ν, ¬ q.IsRoot s := ae_iff.mpr
      (by simpa only [not_not] using (finite_setOfPred_isRoot hn).measure_zero ν)
    filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae hroot] with s hs hr
    have hs0 : s ≠ 0 := norm_ne_zero_iff.mp ((show ‖s‖ = 1 from hs).trans_ne one_ne_zero)
    intro h
    exact hr (show q.eval s = 0 by rw [he s hs0, h, mul_zero])
  have hm : MeasurableSet {z : (ι → F) × F | MvPolynomial.eval (y + z.2⁻¹ • z.1) p ≠ 0} :=
    ((MvPolynomial.continuous_eval p).measurable.comp (measurable_radial y))
      (measurableSet_singleton (0 : F)).compl
  have hs : ∀ᵐ s ∂ν.restrict S, ∀ᵐ x ∂μ, MvPolynomial.eval (y + s⁻¹ • x) p ≠ 0 :=
    (Measure.ae_ae_comm hm).mp (ae_of_all μ hx)
  obtain ⟨s, hs, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (unitSphere_measure_ne_zero ν) hs
  have hT := measurePreserving_radial μ y s hs
  have hmeas : MeasurableSet {z : ι → F | MvPolynomial.eval z p ≠ 0} :=
    (MvPolynomial.continuous_eval p).measurable (measurableSet_singleton (0 : F)).compl
  exact hT.map_eq ▸ (ae_map_iff hT.measurable.aemeasurable hmeas).mpr h

/-- Normalize the reciprocal polynomials to be monic before choosing the
one-variable moment bound. This allows a single exponent for every `c`. -/
theorem uniformPolynomialMoment : UniformPolynomialMomentStatement.{u} := by
  intro F _ _ _ _ _ d
  let ν : Measure F := Measure.addHaar
  have : ν.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure F).IsAddHaarMeasure
  obtain ⟨δ, hδ, hbound⟩ := Langlands.Analysis.polynomialNegativePower ν d 1 zero_lt_one
  let S := {s : F | ‖s‖ = 1}
  have hS : IsCompact S := unitSphere_compact F
  obtain ⟨M, hM, hpoly⟩ := hbound S hS
  refine ⟨δ, hδ, ?_⟩
  intro ι _ _ _ μ _ K hK c hc
  obtain ⟨A, hA, havg⟩ := radialAverage F ι ν μ K hK
  let D := ENNReal.ofReal (c ^ (-δ))
  have hD : D < ∞ := ENNReal.ofReal_lt_top
  refine ⟨A * (D * M), ENNReal.mul_lt_top hA (ENNReal.mul_lt_top hD hM), ?_⟩
  rintro p hp ⟨y, hy, hyc⟩
  let a := MvPolynomial.eval y p
  have ha : a ≠ 0 := norm_pos_iff.mp (hc.trans_le hyc)
  refine ⟨ae_ne_zero_of_value ν μ p y ha, ?_⟩
  apply havg y hy (D * M) _ (ENNReal.measurable_ofReal.comp
    ((MvPolynomial.continuous_eval p).norm.measurable.pow_const (-δ)))
  intro x
  obtain ⟨q, hdeg, hlc, he⟩ := reciprocalLine F ι d p hp y ha x
  let r := C a⁻¹ * q
  have hr : r.natDegree = d := (natDegree_C_mul_of_isUnit (inv_ne_zero ha).isUnit q).trans hdeg
  have hrlc : 1 ≤ ‖r.leadingCoeff‖ := by
    rw [show r = C a⁻¹ * q from rfl, leadingCoeff_mul, leadingCoeff_C, hlc,
      inv_mul_cancel₀ ha, norm_one]
  calc
    _ ≤ ∫⁻ s in S, D * ENNReal.ofReal (‖r.eval s‖ ^ (-δ)) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with s hs
      change ‖s‖ = 1 at hs
      have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)
      have hnorm : ‖MvPolynomial.eval (y + s⁻¹ • x) p‖ = ‖a‖ * ‖r.eval s‖ := by
        rw [← norm_mul, show r = C a⁻¹ * q from rfl, eval_mul, eval_C,
          mul_inv_cancel_left₀ ha, he s hs0, norm_mul, norm_pow, hs, one_pow, one_mul]
      rw [Function.comp_apply, hnorm, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hc hyc (neg_nonpos.mpr hδ.le))) le_rfl
    _ = D * ∫⁻ s in S, ENNReal.ofReal (‖r.eval s‖ ^ (-δ)) ∂ν :=
      lintegral_const_mul' _ _ hD.ne
    _ ≤ D * M := mul_le_mul' le_rfl (hpoly r hr hrlc)

/-- Reciprocal line restriction, radial averaging and uniform negative moments. -/
theorem polynomialMoments : PolynomialMomentsStatement.{u} :=
  ⟨reciprocalLine, radialAverage, uniformPolynomialMoment⟩

end Langlands.Endoscopy.Weighted
