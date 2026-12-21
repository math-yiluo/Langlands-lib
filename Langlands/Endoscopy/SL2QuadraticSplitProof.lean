import Langlands.HarmonicAnalysis.RowTensorDecompositionProof
import Langlands.Representation.CyclicRestriction
import Langlands.Endoscopy.SL2NormalizedDerivative
import Langlands.Endoscopy.SL2BruhatJacquetProof
import Langlands.Endoscopy.SL2JacquetProof
import Langlands.Representation.Induction.CompactQuotientProof
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof
import Langlands.Representation.Smooth.Schur.Proof

/-! # Splitting the quadratic principal series of SL₂ -/

noncomputable section

open MeasureTheory Filter Langlands.HarmonicAnalysis
open Langlands.GroupScheme.SplitExistence Langlands.Endoscopy.TateRecovery
open scoped Topology ComplexConjugate

namespace Langlands.Endoscopy.SL2

universe u

namespace Quadratic

variable {F : Type u} [Field F]

private theorem upper_form (p : B F) : ∃ a b, p.val = sl2Diag a * sl2Upper b := by
  refine ⟨first F p, (↑(first F p)⁻¹ : F) * p.val 0 1, ?_⟩
  symm
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, sl2Upper, Fin.sum_univ_two, -first_val, ← mul_assoc]
  · rfl
  · exact p.property.symm
  · rw [← Units.val_inv_eq_inv_val]
    rfl

private theorem bruhat (g : G F) : ∃ (p : B F), g = p.val ∨ ∃ x : F, g = p.val * chart x := by
  by_cases h : g 1 0 = 0
  · exact ⟨⟨g,h⟩, Or.inl rfl⟩
  let x := (g 1 0)⁻¹ * g 1 1
  have hp : (g * (chart x)⁻¹) 1 0 = 0 := by
    have hi : ((chart x)⁻¹ : G F).val = !![x, 1; -1, 0] := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
      simp [chart_matrix]
      rfl
    rw [Matrix.SpecialLinearGroup.coe_mul, hi, Matrix.mul_apply]
    simp [Fin.sum_univ_two, x, h]
  exact ⟨⟨_, hp⟩, Or.inr ⟨x, (inv_mul_cancel_right g (chart x)).symm⟩⟩

variable [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem lower_cont : Continuous (sl2Lower (R := F)) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

private theorem compact_quotient : CompactSpace (Induction.LeftQuotient (B F)) := by
  let U := {x | ValuativeRel.valuation F x ≤ 1}
  have hc : IsCompact U := IsNonarchimedeanLocalField.isCompact_closedBall F 1
  let q := Induction.quotientMap (B F)
  have hq : Continuous q := continuous_quotient_mk'
  have he (g : G F) (p : B F) : q (p.val * g) = q g := by
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [mul_inv_cancel_right]
    exact p.property
  have hl : sl2Lower (0 : F) = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sl2Lower]
  suffices Set.univ ⊆ (q ∘ chart) '' U ∪ (q ∘ sl2Lower) '' U by
    rw [Set.univ_subset_iff] at this
    exact ⟨this ▸ ((hc.image (hq.comp continuous_chart)).union (hc.image (hq.comp lower_cont)))⟩
  rintro ⟨g⟩ -
  change q g ∈ _
  obtain ⟨p, rfl | ⟨x, rfl⟩⟩ := bruhat g
  · right
    refine ⟨0, by simp [U], ?_⟩
    simpa [hl] using (he 1 p).symm
  rw [he]
  by_cases hx : x ∈ U
  · exact Or.inl ⟨x,hx,rfl⟩
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (by simp [U])
  rw [chart_eq_lower x hx0]
  right
  refine ⟨x⁻¹, ?_, (he _ (upper (Units.mk0 x hx0)⁻¹ (-x))).symm⟩
  change ValuativeRel.valuation F x⁻¹ ≤ 1
  rw [map_inv₀]
  exact inv_le_one_of_one_le₀ (le_of_not_ge hx)
private theorem cofinal (K : OpenSubgroup (G F)) :
    ∃ L : OpenSubgroup (G F), IsCompact (L : Set (G F)) ∧ L ≤ K := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.totallyDisconnectedSpace F
  have hc : IsClosed {m : Matrix (Fin 2) (Fin 2) F | m.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → F))
  have : LocallyCompactSpace (G F) := hc.locallyCompactSpace
  have : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → F))
  have : TotallyDisconnectedSpace (G F) :=
    inferInstanceAs (TotallyDisconnectedSpace {m : Matrix (Fin 2) (Fin 2) F // m.det = 1})
  exact ((Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ K.mem_nhds_one

private theorem test_set (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] :
    ∃ U : Set F, IsCompact U ∧ IsClopen U ∧ 0 ∈ U := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.totallyDisconnectedSpace F
  obtain ⟨U, hc, ho, h0, _⟩ := exists_compact_clopen (univ_mem : Set.univ ∈ 𝓝 (0 : F))
  exact ⟨U, hc, ho, h0⟩

private theorem admissible (χ : Quasicharacter F) : IsAdmissible (principalSeries χ 0) := by
  let := compact_quotient (F := F)
  let τ := twist (halfModulus F).toMonoidHom (inducing χ 0)
  refine Induction.smoothInduced_isAdmissible_of_compactSpace (B F) τ ⟨?_, fun _ => inferInstance⟩
  obtain ⟨U, hc, ho, h0⟩ := test_set F
  let φ := Hecke.TestFunction.characteristic ho hc
  have hφ : φ 0 = 1 := by simp [φ, Hecke.TestFunction.characteristic_apply, h0]
  obtain ⟨v,hv⟩ := (test_isSection χ 0 φ).translate (chart 0)
  have h1 : sectionValue v 1 = 1 := by simp only [hv, one_mul, test_chart, hφ]
  obtain ⟨K,hK⟩ := (show IsSection χ 0 (sectionValue v) from ⟨v,rfl⟩).stabilizer
  intro z
  refine ⟨K.comap (B F).subtype continuous_subtype_val, ?_⟩
  intro b
  have hb : τ b 1 = 1 := by
    have ht : sectionValue v (b.val.val * 1) = τ b.val (sectionValue v 1) := v.val.property b.val 1
    rw [h1, mul_one] at ht
    rw [← ht, ← one_mul b.val.val]
    exact (hK ⟨_, b.property⟩ 1).trans h1
  change τ b.val z = z
  simpa [hb] using (τ b.val).map_smul z (1 : ℂ)

section Analysis

variable {χ : Quasicharacter F} [MeasurableSpace F] [BorelSpace F]

private theorem add_mult [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (μ : AdditiveHaarMeasure F) (g : F → ℂ) :
    (Integrable (tateIntegrand g 1 1) (multiplicativeMeasure μ) ↔ Integrable g μ.measure) ∧
    (∫ x, tateIntegrand g 1 1 x ∂multiplicativeMeasure μ) = ∫ x, g x ∂μ.measure := by
  classical
  have := LocalFieldTopology.t2Space F
  have := LocalField.nhdsNE_zero_neBot F
  have := LocalFieldTopology.secondCountableTopology F
  let g' (x : F) := if x = 0 then (0 : ℂ) else g x
  have hg : g' =ᵐ[μ.measure] g := by
    filter_upwards [μ.measure.ae_ne (0 : F)] with x hx
    simp [g', hx]
  rw [← integrable_congr hg, ← integral_congr_ae hg]
  exact tateIntegral_to_additive μ g 1 1 g' (by simp [g']) (fun x => by
    simp [g', x.ne_zero, tateIntegrand, absPower])
private theorem weyl_density (μ : AdditiveHaarMeasure F)
    {f : G F → ℂ} (hf : IsSection 1 1 f) :
    (Integrable (fun x => f (chart x)) μ.measure →
      Integrable (fun x => f (chart x * chart 0)) μ.measure) ∧
    (∫ x, f (chart x * chart 0) ∂μ.measure) = ∫ x, f (chart x) ∂μ.measure := by
  let := borel Fˣ
  have : BorelSpace Fˣ := ⟨rfl⟩
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.secondCountableTopology F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : (multiplicativeMeasure μ).IsHaarMeasure := multiplicativeHaar F μ
  obtain ⟨ha, ea⟩ := add_mult μ (fun x => f (chart x))
  obtain ⟨hb, eb⟩ := add_mult μ (fun x => f (chart x * chart 0))
  have h : tateIntegrand (fun x => f (chart x * chart 0)) 1 1 =
      fun x : Fˣ => tateIntegrand (fun t => f (chart t)) 1 1 (-1 / x) := by
    funext x
    have he : absPower (-1 / x) 1 = absPower x (-1) := by
      rw [div_eq_mul_inv, neg_one_mul, ← absPower_inv']
      simp only [absPower, Units.val_neg, AbsoluteValue.map_neg]
    have hc := hf.covariant x⁻¹ (-(x : F)) (chart (-(↑x⁻¹ : F)))
    have hu (y : Fˣ) : ((1 : Quasicharacter F) y : ℂ) = 1 := rfl
    unfold tateIntegrand
    rw [he, hu, hu, mul_one, mul_one, div_eq_mul_inv, neg_one_mul, Units.val_neg]
    dsimp only
    rw [chart_mul_chart, add_zero]
    change f (sl2Diag x⁻¹ * sl2Upper (-(x : F)) * _) * _ = _
    rw [hc, hu, one_mul, absPower_inv', mul_right_comm, absPower_mul_absPower]
    ring_nf
  rw [h] at hb eb
  refine ⟨fun h => hb.mp ((ha.mpr h).comp_div_left (-1)), ?_⟩
  rw [← eb, integral_div_left_eq_self, ea]

private theorem density_integrable (μ : AdditiveHaarMeasure F)
    {f : G F → ℂ} (hf : IsSection 1 1 f) : Integrable (fun x => f (chart x)) μ.measure := by
  have hz (g : G F → ℂ) (hg : IsSection 1 1 g) (h1 : g 1 = 0) :
      Integrable (fun x => g (chart x)) μ.measure := by
    obtain ⟨φ,rfl⟩ := (family F 1).1 1 _ hg h1
    simp_rw [test_chart]
    exact φ.locallyConstant.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  obtain ⟨U,hc,ho,h0⟩ := test_set F
  let φ := Hecke.TestFunction.characteristic ho hc
  let k := (f 1) • test 1 1 φ
  have hk : IsSection 1 1 k := (test_isSection 1 1 φ).smul _
  have hk1 : k 1 = 0 := by simp [k, test]
  have he : (fun x => f (chart x)) = (fun x => (f - (fun g : G F => k (g * chart 0))) (chart x)) +
      (fun x => k (chart x * chart 0)) := by ext; simp
  rw [he]
  exact (hz _ (hf.sub (hk.translate (chart 0))) (by
    simp [k, test_chart, φ, Hecke.TestFunction.characteristic_apply, h0])).add
      ((weyl_density μ hk).1 (hz _ hk hk1))

private theorem density_invariant (μ : AdditiveHaarMeasure F)
    {f : G F → ℂ} (hf : IsSection 1 1 f) (g : G F) :
    (∫ x, f (chart x * g) ∂μ.measure) = ∫ x, f (chart x) ∂μ.measure := by
  have hp (p : B F) (h : G F) : intertwine μ f (p.val * h) = intertwine μ f h := by
    obtain ⟨a,b,hp⟩ := upper_form p
    rw [hp, intertwine_covariant μ hf]
    rw [show (((1 : Quasicharacter F)⁻¹ a) : ℂ) = 1 by rfl]
    simp [absPower]
  have h1 : intertwine μ f 1 = ∫ x, f (chart x) ∂μ.measure := by simp [intertwine]
  change intertwine μ f g = _
  obtain ⟨p,rfl | ⟨b,rfl⟩⟩ := bruhat g
  · simpa using (hp p 1).trans h1
  rw [hp]
  have he : chart b = chart (0 : F) * sl2Upper b := by simp [chart_mul_upper]
  rw [he]
  have hw := (weyl_density μ (hf.translate (sl2Upper b))).2
  simp only [mul_assoc, chart_mul_upper] at hw
  rw [integral_add_right_eq_self (fun x => f (chart x)) b] at hw
  rw [chart_mul_upper]
  exact hw

omit [MeasurableSpace F] [BorelSpace F] in
private theorem density (hχ : χ ^ 2 = 1) {f g : G F → ℂ}
    (hf : IsSection χ 0 f) (hg : IsSection χ 0 g) :
    IsSection 1 1 (fun x => conj (f x) * g x) := by
  apply (isSection_iff _ _ _).mpr
  constructor
  · intro a b x
    have ha : (χ a : ℂ) ^ 2 = 1 := by
      simpa using congrArg (fun ψ : Quasicharacter F => (ψ a : ℂ)) hχ
    have hnorm : ‖(χ a : ℂ)‖ = 1 := by
      have h := congrArg norm ha
      rw [norm_pow, norm_one] at h
      nlinarith [norm_nonneg (χ a : ℂ)]
    have hc : conj (χ a : ℂ) * (χ a : ℂ) = 1 := by simp [Complex.conj_mul', hnorm]
    have hr : conj (absPower a 1) = absPower a 1 := by simp [absPower, ← Complex.exp_conj]
    rw [hf.covariant, hg.covariant, zero_add, map_mul, map_mul, hr, ← absPower_mul_absPower]
    rw [show ((1 : Quasicharacter F) a : ℂ) = 1 by rfl, one_mul]
    linear_combination (absPower a 1 ^ 2 * conj (f x) * g x) * hc
  · obtain ⟨K,hK⟩ := hf.stabilizer
    obtain ⟨L,hL⟩ := hg.stabilizer
    refine ⟨K ⊓ L, fun k x => ?_⟩
    rw [hK ⟨k.val,k.property.1⟩, hL ⟨k.val,k.property.2⟩]

private theorem unitary (μ : AdditiveHaarMeasure F) (hχ : χ ^ 2 = 1) :
    IsUnitarizable (principalSeries χ 0) := by
  have hs (v : Sections χ 0) : IsSection χ 0 (sectionValue v) := ⟨v,rfl⟩
  let P (v w : Sections χ 0) (x : F) := conj (sectionValue v (chart x)) * sectionValue w (chart x)
  have hi (v w : Sections χ 0) : Integrable (P v w) μ.measure :=
    density_integrable μ (density hχ (hs v) (hs w))
  have hr (v : Sections χ 0) (x : F) : (P v v x).re = ‖sectionValue v (chart x)‖ ^ 2 := by
    simp only [P, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  refine ⟨{ inner := fun v w => ∫ x, P v w x ∂μ.measure
            conj_inner_symm := ?_
            re_inner_nonneg := ?_
            add_left := ?_
            smul_left := ?_
            definite := ?_
            invariant := ?_ }⟩
  · intro v w
    rw [← integral_conj]
    simp [P, mul_comm]
  · intro v
    rw [← integral_re (hi v v)]
    apply integral_nonneg
    intro x
    change 0 ≤ (P v v x).re
    rw [hr]
    exact sq_nonneg _
  · intro v w z
    rw [← integral_add (hi v z) (hi w z)]
    apply integral_congr_ae
    filter_upwards with x
    change conj (sectionValue v (chart x) + sectionValue w (chart x)) * _ = _
    rw [map_add, add_mul]
  · intro v w c
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change conj (c * sectionValue v (chart x)) * _ = _
    rw [map_mul, mul_assoc]
  · intro v hv
    apply sectionValue_injective
    apply section_ext χ 0 (hs v) (hs 0)
    intro x
    change sectionValue v (chart x) = 0
    by_contra hx
    let r := fun y => (P v v y).re
    have hrc : Continuous r := by
      simp only [r, hr]
      exact (hs v).continuous_chart.norm.pow _
    have hr0 : 0 ≤ r := fun y => by simp only [r,hr]; positivity
    have hrx : 0 < r x := by simp only [r, hr]; positivity
    have hpos : 0 < ∫ y, r y ∂μ.measure := by
      rw [integral_pos_iff_support_of_nonneg hr0 (hi v v).re]
      exact ((isOpen_lt continuous_const hrc).measure_pos μ.measure ⟨x,hrx⟩).trans_le
        (measure_mono fun y hy => by exact ne_of_gt hy)
    apply hpos.ne'
    rw [show r = fun y => RCLike.re (P v v y) by rfl, integral_re (hi v v), hv]
    rfl
  · intro g v w
    exact density_invariant μ (density hχ (hs v) (hs w)) g

/-! ## Subtraction at two scales -/

private def weight (χ : Quasicharacter F) (a : Fˣ) := (χ a : ℂ) * absPower a 1

omit [MeasurableSpace F] [BorelSpace F] in
private theorem abs_one (a : Fˣ) :
    absPower a 1 = (LocalField.residueNormalizedAbsoluteValue F (a : F) : ℂ) := by
  unfold absPower
  rw [one_mul, ← Complex.ofReal_exp, Real.exp_log ((LocalField.residueNormalizedAbsoluteValue F).pos a.ne_zero)]

omit [MeasurableSpace F] [BorelSpace F] in
private theorem weight_mul (a b : Fˣ) : weight χ (a * b) = weight χ a * weight χ b := by
  simp only [weight, abs_one, map_mul, Units.val_mul, Complex.ofReal_mul]
  ring

private def gap (χ : Quasicharacter F) (a : Fˣ) (f : G F → ℂ) (x : F) :=
  f (chart x) - weight χ a * f (chart ((a : F) * x))

omit [MeasurableSpace F] [BorelSpace F] in
private theorem gap_compact (a : Fˣ) {f : G F → ℂ} (hf : IsSection χ 0 f) :
    HasCompactSupport (gap χ a f) := by
  have h : ∀ᶠ y : F in 𝓝 0, f (sl2Lower y) = f (sl2Lower (y * (a : F)⁻¹)) := by
    have hc := hf.isLocallyConstant.comp_continuous lower_cont
    have h1 := hc.eventually_eq (0 : F)
    have ht : Tendsto (fun y : F => y * (a : F)⁻¹) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun y : F => y * (a : F)⁻¹) := by fun_prop
      simpa using hc.tendsto (0 : F)
    filter_upwards [h1, ht.eventually h1] with y hy hy'
    exact hy.trans hy'.symm
  obtain ⟨γ,hγ,hγV⟩ := (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mp h
  refine HasCompactSupport.intro (IsNonarchimedeanLocalField.isCompact_closedBall F γ⁻¹) ?_
  intro x hx
  have hlt : γ⁻¹ < ValuativeRel.valuation F x := lt_of_not_ge hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hlt
  have hh : f (sl2Lower x⁻¹) = f (sl2Lower (x⁻¹ * (a : F)⁻¹)) := by
    apply hγV
    change ValuativeRel.valuation F x⁻¹ < γ
    rw [map_inv₀]
    exact inv_lt_of_inv_lt₀ (zero_lt_iff.mpr hγ) hlt
  have hax := mul_ne_zero a.ne_zero hx0
  have he : a * (Units.mk0 ((a : F) * x) hax)⁻¹ = (Units.mk0 x hx0)⁻¹ := by
    rw [show Units.mk0 ((a : F) * x) hax = a * Units.mk0 x hx0 by exact Units.ext rfl, mul_inv]
    simp [← mul_assoc]
  rw [gap, chart_eq_lower x hx0, chart_eq_lower _ hax, hf.covariant, hf.covariant,
    zero_add, mul_inv_rev, hh]
  change weight χ _ * _ - weight χ a * (weight χ _ * _) = 0
  rw [← mul_assoc (weight χ a), ← weight_mul, he, sub_self]

variable (μ : AdditiveHaarMeasure F) (a : Fˣ)

private def functional (χ : Quasicharacter F) (f : G F → ℂ) :=
  ∫ x, gap χ a f x ∂μ.measure

private theorem gap_integrable {f : G F → ℂ} (hf : IsSection χ 0 f) :
    Integrable (gap χ a f) μ.measure :=
  (hf.continuous_chart.sub (continuous_const.mul
    (hf.continuous_chart.comp (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport
      (gap_compact a hf)

private theorem functional_add {f g : G F → ℂ} (hf : IsSection χ 0 f) (hg : IsSection χ 0 g) :
    functional μ a χ (f + g) = functional μ a χ f + functional μ a χ g := by
  unfold functional
  rw [← integral_add (gap_integrable μ a hf) (gap_integrable μ a hg)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [gap, Pi.add_apply]
  ring

omit [BorelSpace F] in
private theorem functional_smul (c : ℂ) (f : G F → ℂ) :
    functional μ a χ (c • f) = c * functional μ a χ f := by
  unfold functional
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [gap, Pi.smul_apply, smul_eq_mul]
  ring

private theorem functional_test (φ : SchwartzBruhat F) :
    functional μ a χ (test χ 0 φ) = (1 - (χ a : ℂ)) * ∫ x, φ x ∂μ.measure := by
  have hi : Integrable (fun x => φ ((a : F) * x)) μ.measure :=
    (φ.locallyConstant.continuous.comp (Homeomorph.mulLeft₀ _ a.ne_zero).continuous
      ).integrable_of_hasCompactSupport (φ.hasCompactSupport.comp_homeomorph
        (Homeomorph.mulLeft₀ _ a.ne_zero))
  have h := (LocalField.residueNormalizedAbsoluteValue F).pos a.ne_zero
  unfold functional gap
  simp_rw [test_chart]
  rw [integral_sub (φ.locallyConstant.continuous.integrable_of_hasCompactSupport
      φ.hasCompactSupport) (hi.const_mul _), integral_const_mul, integral_comp_unit_mul,
    Complex.real_smul, weight, abs_one, Complex.ofReal_inv]
  have hn := Complex.ofReal_ne_zero.mpr h.ne'
  field_simp

private theorem functional_upper {f : G F → ℂ} (hf : IsSection χ 0 f) (t : F) :
    functional μ a χ (fun x => f (x * sl2Upper t)) = functional μ a χ f := by
  obtain ⟨φ,hd,hφ⟩ := exists_difference_chart (family F χ) hf t
  have he : (fun x => f (chart x) - f (chart (x + t))) = (φ : F → ℂ) := by
    funext x
    rw [← hφ, difference, chart_mul_upper]
  have hz := integral_sub_translate_eq_zero μ hf.continuous_chart t (he ▸ φ.hasCompactSupport)
  rw [he] at hz
  have h := functional_add μ a (hf.difference t) (hf.translate (sl2Upper t))
  have hs : difference t f + (fun x : G F => f (x * sl2Upper t)) = f := by
    funext x
    simp [difference]
  rw [hs, hd, functional_test, hz, mul_zero, zero_add] at h
  exact h.symm

private theorem functional_diag {f : G F → ℂ} (hf : IsSection χ 0 f) (b : Fˣ) :
    functional μ a χ (fun x => f (x * (sl2Diag b * sl2Upper 0))) =
      (χ⁻¹ b : ℂ) * absPower b (-0 + 1) * functional μ a χ f := by
  let d := b⁻¹ * b⁻¹
  have h (x : F) : gap χ a (fun g => f (g * (sl2Diag b * sl2Upper 0))) x =
      (χ b⁻¹ : ℂ) * absPower b⁻¹ (0 + 1) * gap χ a f ((d : F) * x) := by
    simp only [gap, chart_mul_diag_upper, hf.covariant, add_zero, zero_add, d]
    rw [mul_left_comm _ (a : F) x]
    ring
  unfold functional
  simp_rw [h]
  rw [integral_const_mul, integral_comp_unit_mul μ.measure d (gap χ a f),
    Complex.real_smul, absPower_two, absPower_inv', map_inv]
  have hχ : ((χ⁻¹ b : ℂˣ) : ℂ) = ((χ b)⁻¹ : ℂˣ) := rfl
  rw [hχ, ← mul_assoc, mul_assoc ((↑(χ b)⁻¹ : ℂ)), absPower_mul_absPower]
  ring_nf

private def operator (χ : Quasicharacter F) (f : G F → ℂ) (g : G F) :=
  functional μ a χ (fun x => f (x * g))

private theorem realized : RealizesIntertwiner χ 0 (operator μ a χ) := by
  apply realizes_of
  · intro f hf
    apply (isSection_iff _ _ _).mpr
    constructor
    · intro b t g
      have hd : sl2Diag b * sl2Upper t = sl2Diag b * sl2Upper 0 * sl2Upper t := by
        rw [mul_assoc, ← sl2Upper_add, zero_add]
      rw [hd, mul_assoc (sl2Diag b * sl2Upper 0)]
      unfold operator
      simp only [← mul_assoc]
      have h := functional_diag μ a (hf.translate (sl2Upper t * g)) b
      have h' := functional_upper μ a (hf.translate g) t
      simp only [← mul_assoc] at h h'
      rw [h, h']
    · obtain ⟨K,hK⟩ := hf.stabilizer
      refine ⟨K, fun k g => ?_⟩
      unfold operator
      simp only [← mul_assoc, hK]
  · intro f g hf hg
    funext x
    exact functional_add μ a (hf.translate x) (hg.translate x)
  · intro c f _
    funext x
    exact functional_smul μ a c (fun y => f (y * x))
  · intro f h _
    funext x
    simp only [operator, mul_assoc]

private theorem reducible (μ : AdditiveHaarMeasure F) (hne : χ ≠ 1) (hχ : χ ^ 2 = 1) :
    ¬ (principalSeries χ 0).IsIrreducible := by
  intro hirr
  obtain ⟨a,ha⟩ : ∃ a : Fˣ, (χ a : ℂ) ≠ 1 := by
    by_contra! he
    exact hne (DFunLike.ext _ _ fun a => Units.ext (he a))
  have hr := realized (χ := χ) μ a
  unfold RealizesIntertwiner at hr
  have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by rwa [← pow_two])
  rw [hinv, neg_zero] at hr
  obtain ⟨A,hA⟩ := hr
  obtain ⟨c,hc,-⟩ := admissibleSchur_scalarEndomorphism _ (admissible χ) hirr A
  obtain ⟨U,hU,ho,h0⟩ := test_set F
  let φ := Hecke.TestFunction.characteristic ho hU
  have hφ : (∫ x, φ x ∂μ.measure) ≠ 0 := by
    have hpos := ho.isOpen.measure_pos μ.measure ⟨_,h0⟩
    simp only [φ, Hecke.TestFunction.characteristic_apply,
      integral_indicator ho.isClosed.measurableSet, setIntegral_const, Complex.real_smul, mul_one]
    exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hpos.ne' hU.measure_lt_top.ne).ne'
  obtain ⟨v,hv⟩ := test_isSection χ 0 φ
  have he := congrFun (hA v) 1
  rw [hc] at he
  change c * sectionValue v 1 = functional μ a χ (fun x => sectionValue v (x * 1)) at he
  simp only [mul_one, hv, functional_test] at he
  have hz : test χ 0 φ 1 = 0 := by simp [test]
  rw [hz, mul_zero] at he
  exact mul_ne_zero (sub_ne_zero.mpr ha.symm) hφ he.symm

end Analysis

variable {χ : Quasicharacter F} {V W : Subrepresentation (principalSeries χ 0)}

private def incl (V : Subrepresentation (principalSeries χ 0)) :
    V.toRepresentation.IntertwiningMap (principalSeries χ 0) :=
  ⟨V.toSubmodule.subtype, fun _ => rfl⟩

private theorem proportional {X : Type*} [AddCommGroup X] [Module ℂ X]
    (hd : Module.finrank ℂ X = 1) (L M : X →ₗ[ℂ] ℂ) (z : X) (he : M z ≠ 0) :
    ∃ c : ℂ, ∀ x : X, L x = c * M x := by
  have hz : z ≠ 0 := fun h => he (by rw [h, map_zero])
  let c := L z / M z
  have hc : L z = c * M z := (div_mul_cancel₀ _ he).symm
  refine ⟨c, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℂ {z} := by
    rw [(finrank_eq_one_iff_of_nonzero z hz).mp hd]
    exact Submodule.mem_top
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hc, mul_left_comm]

/-- Evaluating an intertwiner at the identity gives a functional on the
Jacquet line. Right translation recovers the full map from this functional. -/
private theorem scalar_inclusion (hB : BruhatJacquetStatement F) (hV : V ≠ ⊥)
    (hd : Module.finrank ℂ (Jacquet.Coinvariants V.toRepresentation (unipotent F)) = 1)
    (T : V.toRepresentation.IntertwiningMap (principalSeries χ 0)) :
    ∃ c : ℂ, ∀ v : V.toSubmodule, T v = c • v.val := by
  obtain ⟨_, _, ev, hev, _⟩ := hB χ 0
  let E (f : V.toRepresentation.IntertwiningMap (principalSeries χ 0)) :=
    ev.comp (Jacquet.map (unipotent F) (B F) borel_le_normalizer f).toLinearMap
  let q := Jacquet.mk V.toRepresentation (unipotent F)
  obtain ⟨v, hv, hv0⟩ := exists_section_one_ne_zero hV
  let z := q ⟨v, hv⟩
  have he : E (incl V) z ≠ 0 := by
    change ev (Jacquet.mk (principalSeries χ 0) (unipotent F) v) ≠ 0
    rwa [hev]
  obtain ⟨c, hall⟩ := proportional hd (E T) (E (incl V)) z he
  have h1 (w : V.toSubmodule) : sectionValue (T w) 1 = c * sectionValue w.val 1 := by
    rw [← hev, ← hev]
    exact hall (q w)
  refine ⟨c, fun w => sectionValue_injective χ 0 ?_⟩
  funext g
  have ht := h1 (V.toRepresentation g w)
  rw [T.isIntertwining] at ht
  change sectionValue (T w) (1 * g) = c * sectionValue w.val (1 * g) at ht
  rw [one_mul] at ht
  exact ht

private theorem irreducible (hB : BruhatJacquetStatement F) (hV : V ≠ ⊥)
    (hd : Module.finrank ℂ (Jacquet.Coinvariants V.toRepresentation (unipotent F)) = 1)
    (hu : IsUnitarizable (principalSeries χ 0)) : V.toRepresentation.IsIrreducible := by
  have : Nontrivial V.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h => hV (Subrepresentation.toSubmodule_injective h))
  obtain ⟨b⟩ := hu
  have hi : Function.Injective (incl V) := Subtype.val_injective
  have hs := admissibleUnitarySemisimplicity (G F) cofinal _ V.toRepresentation
    (isAdmissible_of_injective (incl V) hi (admissible χ)) ⟨b.comap (incl V) hi⟩
  apply CyclicRestriction.isIrreducible_of_scalar_ends _ hs
  intro T
  obtain ⟨c, hc⟩ := scalar_inclusion hB hV hd ((incl V).comp T)
  exact ⟨c, LinearMap.ext fun v => Subtype.ext (hc v)⟩

private theorem hom_zero (hB : BruhatJacquetStatement F) (hV : V ≠ ⊥)
    (hd : Module.finrank ℂ (Jacquet.Coinvariants V.toRepresentation (unipotent F)) = 1)
    (h : IsCompl V W) (T : V.toRepresentation.IntertwiningMap W.toRepresentation) : T = 0 := by
  obtain ⟨c, hc⟩ := scalar_inclusion hB hV hd ((incl W).comp T)
  have hdj := (FiniteQuotientAveraging.isCompl_toSubmodule _ h).disjoint
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (T v).val = 0
  refine Submodule.disjoint_def.mp hdj _ ?_ (T v).property
  have hc' : (T v).val = c • v.val := hc v
  rw [hc']
  exact V.toSubmodule.smul_mem _ v.property
private theorem proper (hB : BruhatJacquetStatement F)
    (hr : ¬ (principalSeries χ 0).IsIrreducible) :
    ∃ V : Subrepresentation (principalSeries χ 0), V ≠ ⊥ ∧ V ≠ ⊤ := by
  obtain ⟨hd, hrk, _⟩ := hB χ 0
  have : Nontrivial (Jacquet.Coinvariants (principalSeries χ 0) (unipotent F)) :=
    Module.finrank_pos_iff.mp (hrk.symm ▸ (by decide : 0 < 2))
  have : Nontrivial (Sections χ 0) :=
    (Jacquet.mk_surjective (principalSeries χ 0) (unipotent F)).nontrivial
  have hn : Nontrivial (Subrepresentation (principalSeries χ 0)) :=
    ⟨⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩⟩
  by_contra! h
  exact hr ((isSimpleOrder_iff _).mpr ⟨hn, fun U => or_iff_not_imp_left.mpr (h U)⟩)

private theorem split_of_bruhat [CharZero F] (hB : BruhatJacquetStatement F) :
    QuadraticSplitStatement F := by
  intro _ χ hne hχ
  let := borel F
  have : BorelSpace F := ⟨rfl⟩
  have := LocalFieldTopology.t2Space F
  let μ : AdditiveHaarMeasure F := ⟨Measure.addHaar, inferInstance, inferInstance⟩
  have hu := unitary μ hχ
  have := admissibleUnitarySemisimplicity (G F) cofinal _ (principalSeries χ 0) (admissible χ) hu
  obtain ⟨V, hV, hV'⟩ := proper hB (reducible μ hne hχ)
  obtain ⟨W, h⟩ := exists_isCompl V
  have hW : W ≠ ⊥ := fun hw => hV' (by simpa only [hw, sup_bot_eq] using h.sup_eq_top)
  have lv := jacquetLine_of_isCompl hB h hV hW
  have lw := jacquetLine_of_isCompl hB h.symm hW hV
  rw [zero_add] at lv lw
  exact ⟨V, W, h, irreducible hB hV lv.2.1 hu, irreducible hB hW lw.2.1 hu,
    hom_zero hB hV lv.2.1 h, lv, lw⟩

end Quadratic

/-- The two irreducible summands of the principal series induced from a
nontrivial quadratic character, with their unnormalized Jacquet lines. -/
theorem quadraticSplit (F : Type u) [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] : QuadraticSplitStatement F :=
  Quadratic.split_of_bruhat (bruhatJacquet F)

end Langlands.Endoscopy.SL2
