import Langlands.Group.GL.LocalFieldTopology
import Langlands.LocalField.SmallUnitRoots
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarDensity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

namespace Langlands.KazhdanPatterson.Quadratic

open MeasureTheory MeasureTheory.Measure _root_.Topology
open scoped ENNReal NNReal

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

abbrev Classes (F : Type u) [Field F] := Fˣ ⧸ (powMonoidHom (α := Fˣ) 2).range

instance finiteClasses : Finite (Classes F) :=
  GaloisCohomology.Local.finite_quotient_range_powMonoidHom (by norm_num : ((2 : ℕ) : F) ≠ 0)

abbrev rep (q : Classes F) : Fˣ := Quotient.out q

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem rep_spec (q : Classes F) : (rep q : Classes F) = q := Quotient.out_eq _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem exists_sq {a b : Fˣ} (h : (a : Classes F) = (b : Classes F)) :
    ∃ y : Fˣ, b = a * y ^ 2 := by
  obtain ⟨y, hy⟩ := QuotientGroup.eq.mp h
  exact ⟨y, (inv_mul_eq_iff_eq_mul.mp hy.symm)⟩

private theorem proper_sq : IsProperMap (fun x : Fˣ => x ^ 2) := by
  have hopen := (LocalField.powerMapProperties_units_field F (by decide : 2 ≠ 0)).2
  have hr : IsClosed (Set.range fun x : Fˣ => x ^ 2) :=
    (powMonoidHom (α := Fˣ) 2).range.isClosed_of_isOpen (hopen.isOpen_range)
  have he (x y : Fˣ) : x ^ 2 = y ^ 2 ↔ x = y ∨ x = -y := by
    simp only [← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_neg, sq_eq_sq_iff_eq_or_eq_neg]
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨continuous_pow _, ?_, ?_⟩
  · intro s hs
    have hneg : Continuous (fun x : Fˣ => -x) := by
      rw [show (fun x : Fˣ => -x) = (fun x => (-1 : Fˣ) * x) by funext x; ext; simp]
      exact continuous_const.mul continuous_id
    have ho := hopen _ ((hs.union (hs.preimage hneg)).isOpen_compl)
    convert hr.sdiff ho using 1
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, ?_⟩
      rintro ⟨y, hy, h⟩
      apply hy
      rcases (he y x).mp h with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr (by simpa using hx)
    · rintro ⟨⟨x, rfl⟩, h⟩
      by_cases hx : x ∈ s
      · exact ⟨x, hx, rfl⟩
      by_cases hx' : -x ∈ s
      · exact ⟨-x, hx', (he _ _).mpr (Or.inr rfl)⟩
      exact (h ⟨x, not_or.mpr ⟨hx, hx'⟩, rfl⟩).elim
  · intro z
    by_cases hz : ∃ x : Fˣ, x ^ 2 = z
    · obtain ⟨x, rfl⟩ := hz
      exact (Set.finite_singleton x |>.insert (-x) |>.subset (fun y hy => by
        simpa [or_comm] using (he y x).mp hy)).isCompact
    · exact (Set.finite_empty.subset fun x hx => (hz ⟨x,hx⟩).elim).isCompact


def param (q : Classes F) (y : Fˣ) : Fˣ := (rep q * y ^ 2)⁻¹

omit [CharZero F] in
theorem continuous_param (q : Classes F) : Continuous (param q) :=
  (continuous_const.mul (continuous_pow 2)).inv

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

private theorem haar_sum (ν : Measure Fˣ) [ν.IsHaarMeasure] :
    (Measure.sum (fun q : Classes F => ν.map (param q))).IsHaarMeasure := by
  classical
  let : Fintype (Classes F) := Fintype.ofFinite _
  let m := Measure.sum (fun q : Classes F => ν.map (param q))
  have h (s : Set Fˣ) (hs : MeasurableSet s) : m s = ∑ q, ν (param q ⁻¹' s) := by
    simp only [m, Measure.sum_apply _ hs, Measure.map_apply (continuous_param _).measurable hs,
      tsum_fintype]
  have : IsMulLeftInvariant m := by
    constructor
    intro a
    ext s hs
    rw [Measure.map_apply (measurable_const_mul _) hs, h _ (hs.preimage (measurable_const_mul _)),
      h s hs, ← Equiv.sum_comp (Equiv.mulLeft ((a⁻¹ : Fˣ) : Classes F))
        (fun q => ν (param q ⁻¹' s))]
    refine Finset.sum_congr rfl fun q _ => ?_
    let r := ((a⁻¹ : Fˣ) : Classes F) * q
    obtain ⟨z, hz⟩ := exists_sq (a := rep r) (b := a⁻¹ * rep q) (by
      rw [rep_spec, QuotientGroup.mk_mul, rep_spec])
    change _ = ν (param r ⁻¹' s)
    rw [← measure_preimage_mul ν z (param r ⁻¹' s)]
    congr 1
    ext y
    simp only [Set.mem_preimage, param, mul_pow, ← mul_assoc, ← hz, mul_inv_rev, inv_inv]
    simp only [mul_assoc, mul_comm]
  have hv : IsOpenEmbedding (Units.val : Fˣ → F) := by
    let := LocalGalois.localNormedField F
    exact Units.isOpenEmbedding_val
  let := hv.locallyCompactSpace
  obtain ⟨C⟩ : Nonempty (TopologicalSpace.PositiveCompacts Fˣ) := inferInstance
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior m C C.isCompact C.interior_nonempty
  · obtain ⟨x,hx⟩ := C.interior_nonempty
    let q := ((x⁻¹ : Fˣ) : Classes F)
    obtain ⟨z,hz⟩ := exists_sq (a := rep q) (b := x⁻¹) (rep_spec _)
    have hm : param q z ∈ interior (C : Set Fˣ) := by simpa [param, ← hz] using hx
    rw [h _ C.isCompact.measurableSet]
    apply ne_of_gt
    exact lt_of_lt_of_le (((isOpen_interior.preimage (continuous_param q)).measure_pos ν ⟨z, hm⟩))
      ((measure_mono (Set.preimage_mono interior_subset)).trans
        (Finset.single_le_sum (f := fun q => ν (param q ⁻¹' (C : Set Fˣ)))
          (fun _ _ => zero_le) (Finset.mem_univ q)))
  · rw [h _ C.isCompact.measurableSet]
    refine ENNReal.sum_ne_top.mpr fun q _ => ?_
    have hp : IsProperMap (param q) := (Homeomorph.inv Fˣ).isProperMap.comp
      ((Homeomorph.mulLeft (rep q)).isProperMap.comp proper_sq)
    exact (hp.isCompact_preimage C.isCompact).measure_ne_top

local notation "abv" => LocalField.residueNormalizedAbsoluteValue F

omit [MeasurableSpace Fˣ] [BorelSpace Fˣ] in
private theorem continuous_of_param {f : Fˣ → ℂ} (h : ∀ q, Continuous (f ∘ param q)) :
    Continuous f := by
  refine continuous_def.mpr fun s hs => ?_
  have he : f ⁻¹' s = ⋃ q, param q '' ((f ∘ param q) ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := exists_sq (a := rep (x⁻¹ : Fˣ)) (b := x⁻¹) (rep_spec _)
      have he : param (x⁻¹ : Fˣ) y = x := by rw [param, ← hy, inv_inv]
      exact Set.mem_iUnion.mpr ⟨_, y, by simpa only [Set.mem_preimage, Function.comp_apply, he] using hx, he⟩
    · intro hx
      obtain ⟨q,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
      exact hy
  rw [he]
  refine isOpen_iUnion fun q => ?_
  have ho : IsOpenMap (param q) := (Homeomorph.inv Fˣ).isOpenMap.comp
    ((Homeomorph.mulLeft (rep q)).isOpenMap.comp
      (LocalField.powerMapProperties_units_field F (by decide : 2 ≠ 0)).2)
  exact ho _ (hs.preimage (h q))

variable [MeasurableSpace F] [BorelSpace F]

omit [CharZero F] in
private theorem unit_integral (μ : Measure F) [μ.IsAddHaarMeasure] (hnull : μ {0} = 0) :
    ∃ ν : Measure Fˣ, ν.IsHaarMeasure ∧ ∀ f : F → ℂ,
      (∫ x, f x ∂μ) = (∫ x : Fˣ, (abv (x : F) : ℂ) * f x ∂ν) ∧
      (Integrable f μ ↔ Integrable (fun x : Fˣ => (abv (x : F) : ℂ) * f x) ν) := by
  have hv : IsOpenEmbedding (Units.val : Fˣ → F) := by
    let := LocalGalois.localNormedField F
    exact Units.isOpenEmbedding_val
  have := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  have := LocalFieldTopology.units_totallyDisconnectedSpace F
  obtain ⟨w, _, hw, hν⟩ := HarmonicAnalysis.UnitConjugation.unitHaarDensity hv μ
  refine ⟨_, hν, fun f => ?_⟩
  let G := fun x : Fˣ => (abv (x : F) : ℂ) * f x
  have he : (fun x => w x • G x) = f ∘ (Units.val : Fˣ → F) := by
    funext x
    have H := congrArg ENNReal.toReal (hw x)
    rw [ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.coe_toReal,
      HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue] at H
    change (w x : ℝ) • G x = f x
    rw [H, Complex.real_smul, Complex.ofReal_inv, show G x = (abv (x : F) : ℂ) * f x from rfl, inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.mpr ((abv).pos x.ne_zero).ne')]
  have hp : (μ.comap (Units.val : Fˣ → F)).map Units.val = μ := by
    rw [hv.measurableEmbedding.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    have h0 : ∀ᵐ x ∂μ, x ≠ (0 : F) := by simpa [ae_iff] using hnull
    filter_upwards [h0] with x hx using ⟨Units.mk0 x hx, rfl⟩
  constructor
  · change _ = ∫ x, G x ∂_
    rw [integral_withDensity_eq_integral_smul w.continuous.measurable, he, Function.comp_def,
      ← hv.measurableEmbedding.integral_map, hp]
  · change _ ↔ Integrable G _
    rw [integrable_withDensity_iff_integrable_smul w.continuous.measurable, he,
      ← hv.measurableEmbedding.integrable_map_iff, hp]

omit [MeasurableSpace Fˣ] [BorelSpace Fˣ] in
/-- The factor relating additive Haar to the square-class parametrization is
independent of the integrand and the class. -/
theorem square_integral [Fintype (Classes F)] (μ : Measure F) [μ.IsAddHaarMeasure] (hnull : μ {0} = 0) :
    ∃ c : ℂ, ∀ (f : F → ℂ) (g : Classes F → F → ℂ),
      (∀ q, Continuous (fun x : Fˣ => (abv (x : F) : ℂ) * g q x)) →
      (∀ q, Integrable (g q) μ) →
      (∀ q y, (abv (param q y : F) : ℂ) * f (param q y) = (abv (y : F) : ℂ) * g q y) →
      (∫ x, f x ∂μ) = c * ∑ q, ∫ y, g q y ∂μ := by
  borelize Fˣ
  have hv : IsOpenEmbedding (Units.val : Fˣ → F) := by
    let := LocalGalois.localNormedField F
    exact Units.isOpenEmbedding_val
  have := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  have := hv.isEmbedding.secondCountableTopology
  have := hv.locallyCompactSpace
  obtain ⟨ν,hν,h⟩ := unit_integral μ hnull
  let m := Measure.sum (fun q : Classes F => ν.map (param q))
  have : m.IsHaarMeasure := haar_sum ν
  refine ⟨(ν.haarScalarFactor m : ℝ), fun f g hc hi he => ?_⟩
  let G := fun x : Fˣ => (abv (x : F) : ℂ) * f x
  have H (q : Classes F) : G ∘ param q = fun x : Fˣ => (abv (x : F) : ℂ) * g q x := funext (he q)
  have hG := continuous_of_param (f := G) fun q => (H q).symm ▸ hc q
  have hI : Integrable G m := by
    apply integrable_sum_measure _ (hasSum_fintype _).summable
    intro q
    rw [integrable_map_measure hG.aestronglyMeasurable (continuous_param q).aemeasurable, H]
    exact (h _).2.mp (hi q)
  rw [(h f).1]
  change (∫ x, G x ∂ν) = _
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul ν m, integral_smul_nnreal_measure]
  rw [integral_sum_measure hI, tsum_fintype, NNReal.smul_def, Complex.real_smul]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_map (continuous_param q).aemeasurable hG.aestronglyMeasurable, (h (g q)).1]
  exact integral_congr_ae (Filter.Eventually.of_forall (he q))

end Langlands.KazhdanPatterson.Quadratic
