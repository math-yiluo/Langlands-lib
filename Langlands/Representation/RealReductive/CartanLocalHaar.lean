import Langlands.Representation.RealReductive.CartanWeylSubgroup
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.ZeroGroupHaar

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal

namespace Langlands.RealReductive

universe u v

section LocalComparison

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]

/-- The two factors of a local convolution have interchangeable roles when all sums
lie in the injectivity region. -/
private theorem haar_product_local (e : E → H) (he : Continuous e)
    (ha : ∀ x y, e (x + y) = e x * e y) (μ : Measure H) [μ.IsHaarMeasure] [SFinite μ]
    (ν : Measure E) [ν.IsAddHaarMeasure] {U V : Set E} (hi : InjOn e V)
    (hs : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ V) {B : Set E} (hb : B ⊆ U)
    (hU : MeasurableSet U) (hB : MeasurableSet B) (hU' : MeasurableSet (e '' U))
    (hB' : MeasurableSet (e '' B)) : ν B * μ (e '' U) = ν U * μ (e '' B) := by
  classical
  let F (S T : Set E) (x : E) (y : H) : ℝ≥0∞ :=
    S.indicator 1 x * (e '' T).indicator 1 ((e x)⁻¹ * y)
  have mass (S T : Set E) (hS : MeasurableSet S) (hT : MeasurableSet (e '' T)) :
      (∫⁻ y, ∫⁻ x, F S T x y ∂ν ∂μ) = ν S * μ (e '' T) := by
    have hm : Measurable (Function.uncurry (F S T)) :=
      ((measurable_const.indicator hS).comp measurable_fst).mul
        ((measurable_const.indicator hT).comp
          (((he.measurable.comp measurable_fst).inv).mul measurable_snd))
    rw [← lintegral_lintegral_swap hm.aemeasurable]
    have hinner (x : E) : (∫⁻ y, F S T x y ∂μ) = S.indicator 1 x * μ (e '' T) := by
      unfold F
      have hme : Measurable (fun y => (e '' T).indicator (1 : H → ℝ≥0∞) ((e x)⁻¹ * y)) :=
        (measurable_const.indicator hT).comp (measurable_const.mul measurable_id)
      rw [lintegral_const_mul _ hme, lintegral_mul_left_eq_self, lintegral_indicator_one hT]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (show Measurable (S.indicator (1 : E → ℝ≥0∞)) from measurable_const.indicator hS), lintegral_indicator_one hS]
  rw [← mass B U hB hU', ← mass U B hU hB']
  apply lintegral_congr
  intro y
  have hmem {S T : Set E} (x : E) :
      x ∈ S ∧ (e x)⁻¹ * y ∈ e '' T ↔ ∃ z ∈ T, x ∈ S ∧ e (x + z) = y := by
    simp only [mem_image, ha, eq_inv_mul_iff_mul_eq]
    aesop
  have hval (S T : Set E) (x : E) : F S T x y =
      (if x ∈ S ∧ (e x)⁻¹ * y ∈ e '' T then 1 else 0) := by
    by_cases h : x ∈ S <;> by_cases k : (e x)⁻¹ * y ∈ e '' T <;> simp [F, h, k]
  by_cases hy : ∃ w ∈ V, e w = y
  · obtain ⟨w, hw, hwy⟩ := hy
    have hiff (S T : Set E) (hS : S ⊆ U) (hT : T ⊆ U) (x : E) :
        x ∈ S ∧ (e x)⁻¹ * y ∈ e '' T ↔ x ∈ S ∧ w - x ∈ T := by
      rw [hmem]
      constructor
      · rintro ⟨z, hz, hx, heq⟩
        have h := hi (hs x (hS hx) z (hT hz)) hw (heq.trans hwy.symm)
        exact ⟨hx, by rw [← h, add_sub_cancel_left]; exact hz⟩
      · rintro ⟨hx, hz⟩
        exact ⟨_, hz, hx, by rw [add_sub_cancel, hwy]⟩
    rw [← lintegral_sub_left_eq_self (μ := ν) (fun x => F U B x y) w]
    apply lintegral_congr
    intro x
    simp only [hval, hiff B U hb Subset.rfl, hiff U B Subset.rfl hb, sub_sub_cancel, and_comm]
  · have hn (S T : Set E) (hS : S ⊆ U) (hT : T ⊆ U) (x : E) : F S T x y = 0 := by
      rw [hval, ite_eq_right]
      intro h
      obtain ⟨z, hz, hx, heq⟩ := (hmem x).mp h
      exact hy ⟨_, hs x (hS hx) z (hT hz), heq⟩
    exact lintegral_congr fun x => (hn B U hb Subset.rfl x).trans (hn U B Subset.rfl hb x).symm

private theorem exists_chart_haar (e : E → H) (he : Continuous e)
    (ha : ∀ x y, e (x + y) = e x * e y) (μ : Measure H) [μ.IsHaarMeasure] [SFinite μ]
    {U V : Set E} (hi : InjOn e V) (hs : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ V)
    (hU : IsOpen U) (h0 : 0 ∈ U) (hU' : IsOpen (e '' U)) (hc : IsCompact (closure U)) :
    ∃ ν : Measure E, ν.IsAddHaarMeasure ∧ (ν.restrict U).map e = μ.restrict (e '' U) := by
  let ν : Measure E := Measure.addHaar
  have : ν.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure E).IsAddHaarMeasure
  have hn : U.Nonempty := ⟨0, h0⟩
  have hν : ν U ≠ 0 := (hU.measure_pos ν hn).ne'
  have hμ : μ (e '' U) ≠ 0 := (hU'.measure_pos μ (hn.image e)).ne'
  have hν' : ν U ≠ ⊤ := (lt_of_le_of_lt (measure_mono subset_closure) hc.measure_lt_top).ne
  have hμ' : μ (e '' U) ≠ ⊤ := (lt_of_le_of_lt (measure_mono (image_mono subset_closure))
    (hc.image he).measure_lt_top).ne
  refine ⟨(μ (e '' U) / ν U) • ν,
    IsAddHaarMeasure.smul ν (ENNReal.div_pos hμ hν').ne' (ENNReal.div_ne_top hμ' hν), ?_⟩
  ext s hsm
  rw [Measure.map_apply he.measurable hsm, Measure.restrict_apply (he.measurable hsm),
    Measure.restrict_apply hsm, Measure.smul_apply, smul_eq_mul]
  have him : e '' (e ⁻¹' s ∩ U) = s ∩ e '' U := by ext y; simp; aesop
  have hp := haar_product_local e he ha μ ν hi hs (inter_subset_right (s := e ⁻¹' s) (t := U))
    hU.measurableSet ((he.measurable hsm).inter hU.measurableSet) hU'.measurableSet
    (him.symm ▸ hsm.inter hU'.measurableSet)
  rw [him] at hp
  rw [mul_comm, ← mul_div_assoc, hp, mul_comm, ENNReal.mul_div_cancel_right hν hν']

end LocalComparison

namespace RealReductiveGroup

open Langlands.LinearLieGroup
open private isExpLieAlgebra_cartanUnits from Langlands.Representation.RealReductive.CartanWeylSubgroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}
    (h₀ : R.zeroGroup = ⊤) (hh : R.IsThetaStableCartan h)

/-- The exponential of the entire Cartan algebra with values in the norm-one Cartan subgroup
when the norm-one subgroup is full. -/
def fullCartanExp (h₀ : R.zeroGroup = ⊤) (hh : R.IsThetaStableCartan h) (X : h) :
    R.cartanSubgroup h := by
  refine ⟨(R.fullSliceEquiv h₀).symm (R.exp X), R.mem_cartanSubgroup.mpr ?_⟩
  intro Z hZ
  apply (R.adjoint_eq_self_iff_commute _ Z).mpr
  change Commute (R.toUnits (R.exp X) : A) (Z : A)
  rw [R.coe_toUnits_exp]
  exact (R.commute_of_mem_thetaStableCartan hh X.property hZ).exp_left

@[simp] theorem coe_fullCartanExp (X : h) : (R.fullCartanExp h₀ hh X : G) = R.exp X := rfl

theorem continuous_fullCartanExp : Continuous (R.fullCartanExp h₀ hh) :=
  ((R.fullSliceEquiv h₀).symm.continuous.comp
    (R.continuous_exp.comp continuous_subtype_val)).subtype_mk _

theorem fullCartanExp_add (X Y : h) :
    R.fullCartanExp h₀ hh (X + Y) = R.fullCartanExp h₀ hh X * R.fullCartanExp h₀ hh Y := by
  apply Subtype.ext
  apply Subtype.ext
  apply R.toUnits_injective
  apply Units.ext
  change (R.toUnits (R.exp (↑(X + Y))) : A) = (R.toUnits (R.exp X * R.exp Y) : A)
  rw [map_mul, Units.val_mul, R.coe_toUnits_exp, R.coe_toUnits_exp, R.coe_toUnits_exp]
  exact exp_add_of_commute' (R.commute_of_mem_thetaStableCartan hh X.property Y.property)

private theorem fullCartanExp_chart :
    ∃ U V : Set h, IsOpen U ∧ 0 ∈ U ∧ IsCompact (closure U) ∧
      InjOn (R.fullCartanExp h₀ hh) V ∧ (∀ x ∈ U, ∀ y ∈ U, x + y ∈ V) ∧
      IsOpen (R.fullCartanExp h₀ hh '' U) := by
  let hc := isExpLieAlgebra_cartanUnits R hh.1
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_nhd.mem_nhds hc.zero_mem_nhd)
  let U := Metric.ball (0 : h) (ε / 2)
  let V := Metric.ball (0 : h) ε
  have hp : 0 < ε / 2 := half_pos hε
  have hmem {X : h} (hx : X ∈ V) : ((X : R.lieAlgebra) : A) ∈ hc.nhd := by
    apply hsub
    exact hx
  have : ProperSpace h := FiniteDimensional.proper ℝ h
  refine ⟨U, V, Metric.isOpen_ball, Metric.mem_ball_self hp,
    (isCompact_closedBall (0 : h) _).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall,
    ?_, ?_, ?_⟩
  · intro X hX Y hY hxy
    have he := congrArg (fun z : R.cartanSubgroup h => (R.toUnits (z : G) : A)) hxy
    dsimp only [coe_fullCartanExp] at he
    rw [R.coe_toUnits_exp, R.coe_toUnits_exp] at he
    exact Subtype.ext (Subtype.ext ((expPartialHomeomorph A).injOn
      (hc.nhd_subset (hmem hX)) (hc.nhd_subset (hmem hY)) he))
  · intro X hX Y hY
    simp only [U, V, Metric.mem_ball, dist_zero_right] at *
    linarith [norm_add_le X Y]
  · let W := Metric.ball (0 : A) (ε / 2)
    have hw : W ⊆ hc.nhd := (Metric.ball_subset_ball (half_le_self hε.le)).trans hsub
    let j (y : R.cartanSubgroup h) := (R.toUnits (y : G) : A)
    have hj : Continuous j := Units.continuous_val.comp
      (R.isClosedEmbedding.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
    have he : R.fullCartanExp h₀ hh '' U = j ⁻¹' (expPartialHomeomorph A '' W) := by
      ext y
      constructor
      · rintro ⟨X, hX, rfl⟩
        exact ⟨((X : R.lieAlgebra) : A), hX, (R.coe_toUnits_exp X).symm⟩
      · rintro ⟨Z, hZ, he⟩
        have hunit : expUnit A Z = R.toUnits (y : G) := Units.ext he
        have hz := hc.mem_of_mem_nhd (hw hZ) (show expUnit A Z ∈ R.cartanUnitsSubgroup h from
          ⟨y, hunit.symm⟩)
        obtain ⟨X, hX, rfl⟩ := hz
        refine ⟨⟨R.zeroLieAlgebraInclusion X, hX⟩, hZ, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        apply R.toUnits_injective
        exact (R.toUnits_exp (R.zeroLieAlgebraInclusion X)).trans hunit
    rw [he]
    exact ((expPartialHomeomorph A).isOpen_image_of_subset_source Metric.isOpen_ball
      (hw.trans hc.nhd_subset)).preimage hj

/-- On one open exponential chart the pullback of Haar measure is additive Haar measure.
The measure and chart work simultaneously for all integrable functions supported there. -/
theorem exists_fullCartanExp_haar (h₀ : R.zeroGroup = ⊤) (hh : R.IsThetaStableCartan h)
    [MeasurableSpace h] [BorelSpace h] (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] :
    ∃ (U : Set h) (ν : Measure h), IsOpen U ∧ 0 ∈ U ∧ InjOn (R.fullCartanExp h₀ hh) U ∧
      IsOpen (R.fullCartanExp h₀ hh '' U) ∧ ν.IsAddHaarMeasure ∧
      ∀ f : R.cartanSubgroup h → ℂ, Integrable f μH →
        (∀ y, y ∉ R.fullCartanExp h₀ hh '' U → f y = 0) →
        IntegrableOn (f ∘ R.fullCartanExp h₀ hh) U ν ∧
          (∫ y, f y ∂μH) = ∫ X in U, f (R.fullCartanExp h₀ hh X) ∂ν := by
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have : LocallyCompactSpace (R.cartanSubgroup h) := (R.isClosed_cartanSubgroup h).locallyCompactSpace
  have : SecondCountableTopology (R.cartanSubgroup h) :=
    TopologicalSpace.Subtype.secondCountableTopology (R.cartanSubgroup h : Set R.zeroGroup)
  obtain ⟨U, V, hu, h0, hc, hi, hs, ho⟩ := R.fullCartanExp_chart h₀ hh
  have he := R.continuous_fullCartanExp h₀ hh
  obtain ⟨ν, hν, hm⟩ := exists_chart_haar _ he (R.fullCartanExp_add h₀ hh) μH hi hs hu h0 ho hc
  refine ⟨U, ν, hu, h0, hi.mono (fun x hx => by simpa using hs x hx 0 h0), ho, hν, ?_⟩
  intro f hf hsupp
  have hfm : Integrable f ((ν.restrict U).map (R.fullCartanExp h₀ hh)) := by
    rw [hm]
    exact hf.integrableOn
  refine ⟨(integrable_map_measure hfm.aestronglyMeasurable he.measurable.aemeasurable).mp hfm, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← hm]
  exact integral_map he.measurable.aemeasurable hfm.aestronglyMeasurable

end RealReductiveGroup

end Langlands.RealReductive
