import Langlands.Endoscopy.Weighted.RaoDensity
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # Proof of the measure properties of the square root polynomial density -/

noncomputable section
open Classical MeasureTheory Filter Topology Langlands.LocalField
open scoped ENNReal NNReal Pointwise

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

section Lemmas

variable {ι : Type} {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : ProperSpace F :=
  .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

/-- The normalized absolute value is monotone in the norm of the local field. -/
private theorem absValue_le_of_norm_le {x y : F} (h : ‖x‖ ≤ ‖y‖) :
    residueNormalizedAbsoluteValue F x ≤ residueNormalizedAbsoluteValue F y := by
  have hv := (LocalGalois.localNormedField_le F x y).1 h
  have hq : (1 : ℝ≥0) < (residueCardinality F : ℝ≥0) := by
    exact_mod_cast residueCardinality_gt_one F
  change (WithZeroMulInt.toNNReal hq.ne_zero
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
        (ValuativeRel.valuation F x)) : ℝ) ≤
    (WithZeroMulInt.toNNReal hq.ne_zero
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
        (ValuativeRel.valuation F y)) : ℝ)
  exact NNReal.coe_le_coe.mpr ((WithZeroMulInt.toNNReal_strictMono hq).monotone
    ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).strictMono.monotone hv))

/-- The normalized absolute value of a polynomial is continuous on `F^ι`. -/
private theorem continuous_absEval (P : MvPolynomial ι F) :
    Continuous fun x : ι → F => residueNormalizedAbsoluteValue F (MvPolynomial.eval x P) :=
  (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp (MvPolynomial.continuous_eval P)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- On the line through `x`, the polynomial is a polynomial in one variable. -/
private theorem eval_smul (P : MvPolynomial ι F) (x : ι → F) (s : F) :
    MvPolynomial.eval (s • x) P =
      (MvPolynomial.aeval (fun i => Polynomial.C (x i) * Polynomial.X) P).eval s := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul, hp]
      ring

/-- Along the dilates `a ^ n • x` of a point where `P` does not vanish, the absolute value
of `P` is eventually bounded below by a positive constant. -/
private theorem eventually_lower_bound {P : MvPolynomial ι F} {x : ι → F}
    (hx : MvPolynomial.eval x P ≠ 0) {a : F} (ha : 1 < ‖a‖) :
    ∃ N k : ℕ, ∀ n, N ≤ n →
      (1 : ℝ) / (k + 1) ≤ residueNormalizedAbsoluteValue F (MvPolynomial.eval (a ^ n • x) P) := by
  obtain ⟨p, hp⟩ : ∃ p : Polynomial F, ∀ s : F, MvPolynomial.eval (s • x) P = p.eval s :=
    ⟨_, eval_smul P x⟩
  have hp1 : p.eval 1 = MvPolynomial.eval x P := by rw [← hp, one_smul]
  by_cases hdeg : 0 < p.degree
  · have hz : Tendsto (fun n : ℕ => ‖a ^ n‖) atTop atTop := by
      simp only [norm_pow]
      exact tendsto_pow_atTop_atTop_of_one_lt ha
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((p.tendsto_norm_atTop hdeg hz).eventually_ge_atTop 1)
    refine ⟨N, 0, fun n hn => ?_⟩
    rw [hp]
    have h1 := absValue_le_of_norm_le (x := (1 : F)) (y := p.eval (a ^ n))
      (by rw [norm_one]; exact hN n hn)
    simpa using h1
  · have hc := Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg)
    have hconst : ∀ s, p.eval s = p.eval 1 := fun s => by rw [hc]; simp
    have hpos : 0 < residueNormalizedAbsoluteValue F (MvPolynomial.eval x P) :=
      (residueNormalizedAbsoluteValue F).pos hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    refine ⟨0, k, fun n _ => ?_⟩
    rw [hp, hconst, hp1]
    exact hk.le

/-- The density as the extended real value of a real valued function. -/
private theorem raoDensity_eq_ofReal (O : Set (ι → F)) (P : MvPolynomial ι F) :
    raoDensity O P = fun x => ENNReal.ofReal (O.indicator
      (fun x => Real.sqrt (residueNormalizedAbsoluteValue F (MvPolynomial.eval x P))) x) := by
  funext x
  by_cases hx : x ∈ O <;> simp [raoDensity, hx]

/-- The nonzero values of the density are square roots of integer powers of the residue
cardinality. -/
private theorem countable_range_raoDensity (O : Set (ι → F)) (P : MvPolynomial ι F) :
    (Set.range (raoDensity O P)).Countable := by
  refine ((Set.countable_range fun n : ℤ =>
    ENNReal.ofReal (Real.sqrt ((residueCardinality F : ℝ) ^ n))).insert 0).mono ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ O
  · by_cases hP : MvPolynomial.eval x P = 0
    · left
      simp [raoDensity, hx, hP]
    · right
      refine ⟨WithZero.log (FML.normalizedMultiplicativeValuation F (MvPolynomial.eval x P)), ?_⟩
      simp only [raoDensity, Set.indicator_of_mem hx,
        residueNormalizedAbsoluteValue_of_ne_zero F hP]
  · left
    simp [raoDensity, hx]

variable [Fintype ι]

/-- Dilation by an element of norm greater than one multiplies additive Haar measure on
`F^ι` by a factor greater than one. -/
private theorem one_lt_distribHaarChar [Nonempty ι] {a : F} (ha : 1 < ‖a‖) (ha0 : a ≠ 0)
    (dx : Measure (ι → F)) [dx.IsAddHaarMeasure] :
    1 < (distribHaarChar (ι → F) (Units.mk0 a ha0) : ℝ≥0∞) := by
  set u := Units.mk0 a ha0
  set B : Set (ι → F) := Metric.closedBall 0 1 with hBdef
  have hBtop : dx B ≠ ∞ := (isCompact_closedBall (0 : ι → F) 1).measure_lt_top.ne
  have huB : u • B = Metric.closedBall 0 ‖a‖ := by
    have : u • B = a • B := by
      ext y
      simp [Set.mem_smul_set, u, Units.smul_def]
    rw [this, hBdef, smul_closedBall' ha0, smul_zero, mul_one]
  have hDo : IsOpen (Metric.closedBall (0 : ι → F) ‖a‖ \ B) :=
    (IsUltrametricDist.isOpen_closedBall (0 : ι → F) (by positivity)).sdiff
      Metric.isClosed_closedBall
  have hD : 0 < dx (Metric.closedBall (0 : ι → F) ‖a‖ \ B) := by
    refine hDo.measure_pos dx ⟨fun _ => a, ?_, ?_⟩
    · simp [pi_norm_const]
    · simp [hBdef, pi_norm_const, not_le.mpr ha]
  have hsplit : dx (Metric.closedBall (0 : ι → F) ‖a‖) =
      dx B + dx (Metric.closedBall (0 : ι → F) ‖a‖ \ B) := by
    rw [← measure_union Set.disjoint_sdiff_right hDo.measurableSet,
      Set.union_sdiff_cancel (Metric.closedBall_subset_closedBall ha.le)]
  have hmul := distribHaarChar_mul dx u B
  rw [huB, hsplit] at hmul
  by_contra hle
  push Not at hle
  have h2 : (distribHaarChar (ι → F) u : ℝ≥0∞) * dx B ≤ dx B :=
    mul_le_of_le_one_left bot_le hle
  rw [hmul] at h2
  exact absurd h2 (not_le.mpr (ENNReal.lt_add_right hBtop hD.ne'))

/-- The density has infinite total mass under the dilation hypothesis. -/
private theorem dilation_mass [Nonempty ι] (dx : Measure (ι → F)) [dx.IsAddHaarMeasure]
    (O : Set (ι → F)) (P : MvPolynomial ι F) (hO : IsOpen O)
    (hP : ∃ x ∈ O, MvPolynomial.eval x P ≠ 0) {a : F} (ha : 1 < ‖a‖)
    (hmaps : Set.MapsTo (fun x => a • x) O O) :
    dx.withDensity (raoDensity O P) Set.univ = ∞ := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (one_pos.trans ha)
  have hf := continuous_absEval P
  -- The pieces on which the eventual lower bound is uniform.
  let E : ℕ → ℕ → Set (ι → F) := fun N k =>
    O ∩ ⋂ n, ⋂ (_ : N ≤ n), {x | (1 : ℝ) / (k + 1) ≤
      residueNormalizedAbsoluteValue F (MvPolynomial.eval (a ^ n • x) P)}
  have hEm : ∀ N k, MeasurableSet (E N k) := by
    intro N k
    refine hO.measurableSet.inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_)
    exact (isClosed_le continuous_const (hf.comp (continuous_const_smul _))).measurableSet
  have hU : 0 < dx {x | x ∈ O ∧ MvPolynomial.eval x P ≠ 0} := by
    obtain ⟨x0, hx0, hPx0⟩ := hP
    refine IsOpen.measure_pos dx ?_ ⟨x0, hx0, hPx0⟩
    exact hO.inter (isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const)
  obtain ⟨N, k, hpos⟩ : ∃ N k, 0 < dx (E N k) := by
    by_contra h
    push Not at h
    have hnull : dx (⋃ N, ⋃ k, E N k) = 0 :=
      measure_iUnion_null fun N => measure_iUnion_null fun k => nonpos_iff_eq_zero.mp (h N k)
    refine hU.ne' (measure_mono_null ?_ hnull)
    rintro x ⟨hxO, hxP⟩
    obtain ⟨N, k, hb⟩ := eventually_lower_bound hxP ha
    exact Set.mem_iUnion.2 ⟨N, Set.mem_iUnion.2 ⟨k, hxO, Set.mem_iInter₂.2 fun n hn => hb n hn⟩⟩
  -- Dilation of the piece.
  set u := Units.mk0 a ha0
  set c : ℝ≥0∞ := (distribHaarChar (ι → F) u : ℝ≥0∞)
  have hc : 1 < c := one_lt_distribHaarChar ha ha0 dx
  set w := ENNReal.ofReal (Real.sqrt (1 / (k + 1))) * dx (E N k)
  have hw : w ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by positivity))).ne' hpos.ne'
  have hbound : ∀ n, N ≤ n → w * c ^ n ≤ dx.withDensity (raoDensity O P) Set.univ := by
    intro n hn
    have hscale : dx ((u ^ n) • E N k) = c ^ n * dx (E N k) := by
      rw [← distribHaarChar_mul dx (u ^ n) (E N k), map_pow, ENNReal.coe_pow]
    have hmeas : MeasurableSet ((u ^ n) • E N k) := by
      rw [← Set.preimage_smul_inv]
      exact (continuous_const_smul _).measurable (hEm N k)
    calc w * c ^ n = ENNReal.ofReal (Real.sqrt (1 / (k + 1))) * dx ((u ^ n) • E N k) := by
          rw [hscale]; ring
      _ = ∫⁻ _ in (u ^ n) • E N k, ENNReal.ofReal (Real.sqrt (1 / (k + 1))) ∂dx :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in (u ^ n) • E N k, raoDensity O P y ∂dx := by
          refine setLIntegral_mono' hmeas fun y hy => ?_
          obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.1 hy
          have hpow : (u ^ n) • x = a ^ n • x := by simp [u, Units.smul_def]
          have hyO : a ^ n • x ∈ O := by
            have := hmaps.iterate n hx.1
            rwa [smul_iterate] at this
          rw [hpow]
          simp only [raoDensity, Set.indicator_of_mem hyO]
          exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (Set.mem_iInter₂.1 hx.2 n hn))
      _ ≤ dx.withDensity (raoDensity O P) ((u ^ n) • E N k) := withDensity_apply_le _ _
      _ ≤ dx.withDensity (raoDensity O P) Set.univ := measure_mono (Set.subset_univ _)
  have hlim : Tendsto (fun n => w * c ^ n) atTop (𝓝 ∞) := by
    have := ENNReal.Tendsto.const_mul (a := w)
      (ENNReal.tendsto_pow_atTop_nhds_top_iff.2 hc) (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.mul_top hw] at this
  exact top_le_iff.mp (le_of_tendsto hlim (eventually_atTop.2 ⟨N, hbound⟩))

/-- The density is the indicator of an open set times a continuous function. -/
private theorem measurable_raoDensity (O : Set (ι → F)) (P : MvPolynomial ι F) (hO : IsOpen O) :
    Measurable (raoDensity O P) :=
  (ENNReal.continuous_ofReal.comp
    (Real.continuous_sqrt.comp (continuous_absEval P))).measurable.indicator hO.measurableSet

/-- The conclusions of `RaoSectionDataStatement`, with the auxiliary binders unfolded. -/
private theorem sectionData {κ : Type} [Fintype κ] (dx : Measure (ι → F)) [dx.IsAddHaarMeasure]
    (τ : Measure (κ → F)) [τ.IsAddHaarMeasure] (O : Set (ι → F)) (P : MvPolynomial ι F)
    (hO : IsOpen O) (hP : ∃ x ∈ O, MvPolynomial.eval x P ≠ 0)
    (hdim : Nonempty ι → Nonempty κ ∧ ∃ a : F, 1 < ‖a‖ ∧ Set.MapsTo (fun x => a • x) O O)
    (hzero : IsEmpty ι → IsEmpty κ ∧ ∀ x, raoDensity O P x = τ Set.univ) :
    Measurable (raoDensity O P) ∧ (Set.range (raoDensity O P)).Countable ∧
      SigmaFinite (dx.withDensity (raoDensity O P)) ∧
      (∀ᵐ x ∂(dx.withDensity (raoDensity O P)), x ∈ O) ∧
      dx.withDensity (raoDensity O P) Set.univ = (dx.prod τ) Set.univ ∧
      ∀ T : Set (ι → F), IsCompact T →
        (dx.withDensity (raoDensity O P)).restrict T =
            (dx.restrict T).withDensity (raoDensity O P) ∧
          ∃ K : Set (κ → F), IsCompact K ∧ (∀ x ∈ T, raoDensity O P x ≤ τ K) ∧
            ((∀ z, τ {z} = 0) ∨ (∀ x ∈ T, raoDensity O P x = τ K)) := by
  have hd := measurable_raoDensity O P hO
  refine ⟨hd, countable_range_raoDensity O P, ?_, ?_, ?_, fun T hT => ⟨?_, ?_⟩⟩
  · rw [raoDensity_eq_ofReal]
    infer_instance
  · refine (ae_withDensity_iff hd).2 (Eventually.of_forall fun x hx => ?_)
    by_contra h
    exact hx (by simp [raoDensity, h])
  · rw [← Set.univ_prod_univ, Measure.prod_prod]
    rcases isEmpty_or_nonempty ι with hι | hι
    · obtain ⟨_, hval⟩ := hzero hι
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_congr (fun x => hval x), lintegral_const, mul_comm]
    · obtain ⟨hκ, a, ha, hmaps⟩ := hdim hι
      have : NoncompactSpace (ι → F) := NormedSpace.noncompactSpace F (ι → F)
      have : NoncompactSpace (κ → F) := NormedSpace.noncompactSpace F (κ → F)
      rw [dilation_mass dx O P hO hP ha hmaps, measure_univ_of_isAddLeftInvariant dx,
        measure_univ_of_isAddLeftInvariant τ, ENNReal.top_mul_top]
  · exact restrict_withDensity hT.measurableSet _
  · rcases isEmpty_or_nonempty ι with hι | hι
    · obtain ⟨hκ, hval⟩ := hzero hι
      exact ⟨Set.univ, Set.finite_univ.isCompact, fun x _ => (hval x).le,
        Or.inr fun x _ => hval x⟩
    · obtain ⟨hκ, -⟩ := hdim hι
      obtain ⟨M, hM⟩ := (hT.bddAbove_image (Real.continuous_sqrt.comp
        (continuous_absEval P)).continuousOn)
      have hbd : ∀ x ∈ T, raoDensity O P x ≤ ENNReal.ofReal M := by
        intro x hx
        by_cases hxO : x ∈ O
        · simp only [raoDensity, Set.indicator_of_mem hxO]
          exact ENNReal.ofReal_le_ofReal (hM ⟨x, hx, rfl⟩)
        · simp [raoDensity, hxO]
      have : NoncompactSpace (κ → F) := NormedSpace.noncompactSpace F (κ → F)
      have hlim : Tendsto (fun n : ℕ => τ (Metric.closedBall (0 : κ → F) n)) atTop
          (𝓝 ∞) := by
        have := tendsto_measure_iUnion_atTop (μ := τ)
          (fun m n (hmn : m ≤ n) => Metric.closedBall_subset_closedBall
            (Nat.cast_le.mpr hmn) : Monotone fun n : ℕ => Metric.closedBall (0 : κ → F) n)
        rwa [Metric.iUnion_closedBall_nat, measure_univ_of_isAddLeftInvariant τ] at this
      obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds ENNReal.ofReal_lt_top)).exists
      have : (𝓝[≠] (0 : κ → F)).NeBot := Module.punctured_nhds_neBot F (κ → F) 0
      exact ⟨Metric.closedBall 0 n, isCompact_closedBall 0 n,
        fun x hx => (hbd x hx).trans hn.le, Or.inl fun z => measure_singleton z⟩

end Lemmas

/-- In positive dimension, an open set stable under a dilation by an element of norm greater
than one carries infinite mass for the square root density. -/
theorem raoDilation : RaoDilationStatement.{t} := by
  intro F _ _ _ _ ι _ _ dx _ O P hO hP ⟨a, ha, hmaps⟩
  exact dilation_mass dx O P hO hP ha hmaps

/-- The density and the auxiliary Haar measure satisfy the measure and volume conditions used
for sections, in positive dimension and in dimension zero. -/
theorem raoSectionData : RaoSectionDataStatement.{t} := by
  intro F _ _ _ _ ι κ _ _ dx _ τ _ O P hO hP hdim hzero
  exact sectionData dx τ O P hO hP hdim hzero

/-- Both assertions of `RaoDensityStatement`. -/
theorem raoDensityStatement : RaoDensityStatement.{t} :=
  ⟨raoDilation, raoSectionData⟩

end Langlands.Endoscopy.Weighted.Unramified
