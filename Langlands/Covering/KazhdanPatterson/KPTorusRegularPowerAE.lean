import Langlands.Covering.KazhdanPatterson.KPWeylTorusPowerIntegralProof
import Langlands.BaseChange.EllipticWeylIntegration

/-! # Almost everywhere regular powers on a rational torus modulo scalars -/

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Set BaseChange JacquetLanglands

private theorem ae_open_image {X Y : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : Measure X) [μ.IsHaarMeasure] [SigmaFinite μ]
    (ν : Measure Y) [ν.IsHaarMeasure] [SigmaFinite ν]
    (f : X →* Y) (hc : Continuous f) (ho : IsOpenMap f) (hf : Function.Surjective f)
    {s : Set X} (hs : IsOpen s) (ha : ∀ᵐ x ∂μ, x ∈ s) : ∀ᵐ y ∂ν, y ∈ f '' s := by
  have hm : MeasurableSet {z : Y × X | f z.2 * z.1 ∈ f '' s} :=
    ((ho s hs).preimage ((hc.comp continuous_snd).mul continuous_fst)).measurableSet
  have h : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f x * y ∈ f '' s := by
    apply ae_of_all
    intro y
    obtain ⟨t, rfl⟩ := hf y
    filter_upwards [(quasiMeasurePreserving_mul_right μ t).ae ha] with x hx
    exact ⟨x * t, hx, map_mul f x t⟩
  obtain ⟨x, hx⟩ := ((ae_ae_comm (p := fun y x => f x * y ∈ f '' s) hm).mp h).exists
  filter_upwards [(measurePreserving_mul_left ν (f x)⁻¹).quasiMeasurePreserving.ae hx] with y hy
  simpa only [mul_inv_cancel_left] using hy

open Classical in
private theorem zero_fibre {F : Type} [Field F] {r n : ℕ} (T : WeylTorus F r)
    (s : Set T.val) (hsub : s ⊆ {x : T.val | ¬ x ^ n ∈ T.regularPoints})
    (y : T.val) (hy : y ∈ T.regularPoints) :
    (0 : ℂ) = ∑ᶠ (x : GeneralLinear r F) (_ : x ^ n = y.val),
      if h : x ∈ T.val then s.indicator (fun _ => (1 : ℂ)) ⟨x, h⟩ else 0 := by
  symm
  apply finsum_eq_zero_of_forall_eq_zero
  intro x
  rw [finsum_eq_if]
  by_cases hx : x ^ n = y.val
  · rw [ite_eq_left hx]
    split
    next hmem =>
      apply indicator_of_notMem
      intro hxs
      have he : (⟨x, hmem⟩ : T.val) ^ n = y := Subtype.ext hx
      exact hsub hxs (he.symm ▸ hy)
    next => rfl
  · rw [ite_eq_right hx]

private theorem ae_of_zero_mass {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {p : X → Prop} (hm : MeasurableSet {x | ¬ p x}) (c : ℂ) (hc : c ≠ 0)
    (hzero : ∀ s : Set X, s ⊆ {x | ¬ p x} → Integrable (s.indicator (fun _ => (1 : ℂ))) μ →
      (∫ _ : X, (0 : ℂ) ∂μ) = c * ∫ x, s.indicator (fun _ => (1 : ℂ)) x ∂μ) :
    ∀ᵐ x ∂μ, p x := by
  rw [ae_iff]
  by_contra h
  obtain ⟨s, hs, hsub, hpos, hfin⟩ := exists_subset_measure_lt_top hm (pos_iff_ne_zero.mpr h)
  have hh := hzero s hsub ((integrable_indicator_iff hs).mpr (integrableOn_const hfin.ne))
  have h2 : (μ.real s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  rw [integral_zero, integral_indicator hs, setIntegral_const, Complex.real_smul, mul_one] at hh
  exact mul_ne_zero hc h2 hh.symm

private theorem ae_regular_power {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n] (T : WeylTorus F r)
    [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
    (μ : Measure T.val) [μ.IsHaarMeasure] [SigmaFinite μ] (ho : IsOpen T.regularPoints) :
    ∀ᵐ x ∂μ, x ^ n ∈ T.regularPoints := by
  classical
  have hm : MeasurableSet ((fun x : T.val => x ^ n) ⁻¹' T.regularPoints)ᶜ := by
    apply MeasurableSet.compl
    apply IsOpen.measurableSet
    exact ho.preimage (continuous_pow n)
  have hn : (n : F) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h1 := ((LocalField.residueNormalizedAbsoluteValue F).pos hn).ne'
  refine ae_of_zero_mass (p := fun x : T.val => x ^ n ∈ T.regularPoints) μ hm _ (pow_ne_zero r (Complex.ofReal_ne_zero.mpr h1)) ?_
  intro s hsub hf
  exact kpWeylTorusPowerIntegral F r n T μ _ (fun _ => 0) hf (integrable_zero _ _ _)
    (fun _ _ => rfl) (zero_fibre (n := n) T s hsub)

/-- Almost every central class in a rational Weyl torus has a representative
whose `n`th power is regular semisimple. -/
def KPTorusRegularPowerAEStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n] (T : WeylTorus F r),
    let W := (Subgroup.center (GeneralLinear r F)).subgroupOf T.val
    let Q := T.val ⧸ W
    ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure],
      ∀ᵐ q ∂ν, ∃ t : T.val, IsRegularSemisimple (t.val ^ n) ∧ QuotientGroup.mk t = q

theorem kpTorusRegularPowerAE : KPTorusRegularPowerAEStatement := by
  intro F _ _ _ _ _ r n _ T W Q _ _ ν _
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  have : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  have : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : SecondCountableTopology (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F r
  have : LocallyCompactSpace T.val := T.isClosed_subgroup.locallyCompactSpace
  have : SecondCountableTopology T.val := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have ho : IsOpen T.regularPoints :=
    (regularSemisimpleOpenConull F r).1.preimage continuous_subtype_val
  exact ae_open_image (Measure.haar : Measure T.val) ν (QuotientGroup.mk' W)
    QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe (QuotientGroup.mk'_surjective W)
    (ho.preimage (continuous_pow n)) (ae_regular_power r n T Measure.haar ho)

end Langlands.KazhdanPatterson
