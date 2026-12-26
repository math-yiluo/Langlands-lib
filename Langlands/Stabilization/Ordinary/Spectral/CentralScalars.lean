import Langlands.Stabilization.Ordinary.Spectral.LevelTranslations
import Langlands.Stabilization.Ordinary.Spectral.BranchIntegration

/-! Localizing ordinary traces with central translations and scalar operators
within a fixed central character. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical ComplexConjugate Topology

namespace Langlands.Stabilization.Ordinary.Spectral.UnitaryExpansion

open LeviInputs.Level ScalarLocalization
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel

universe w u v
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {Q : B.Spectra.{u}} {t : ℝ}
    (E : UnitaryExpansion.{w,u,v} L Q t)

/-- An exact action on the regular proper branches. -/
structure Multiplier where
  value : L.Rep S.ambient → ℝ
  bound : ∃ C : ℝ, ∀ π ∈ range E.label, |value π| ≤ C
  realizes : ∀ f, ∃ g, ∀ π ∈ range E.label,
    E.transform g π = (value π : ℂ) * E.transform f π

structure RegularTraces : Prop where
  detects : ∀ π ∈ range E.label, ∃ f, E.transform f π ≠ 0
  continuous : ∀ f, Continuous (E.transform f ∘ E.label)

theorem continuous_multiplier (H : E.RegularTraces) (a : E.Multiplier) :
    Continuous (a.value ∘ E.label) := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨f, hf⟩ := H.detects _ (mem_range_self y)
  obtain ⟨g, hg⟩ := a.realizes f
  have hc := (H.continuous f).continuousAt (x := y)
  have hn : (E.transform f ∘ E.label) y ≠ 0 := hf
  refine ((Complex.continuous_re.continuousAt.comp
    ((H.continuous g).continuousAt.div hc hn))).congr ?_
  filter_upwards [hc.eventually_ne hn] with x hx
  change (E.transform g (E.label x) / E.transform f (E.label x)).re = _
  change E.transform f (E.label x) ≠ 0 at hx
  rw [hg _ (mem_range_self x), mul_div_cancel_right₀ _ hx, Complex.ofReal_re]
  rfl

variable [StandardBorelSpace (L.Rep S.ambient)]

theorem measurable_multiplier (H : E.RegularTraces) (a : E.Multiplier) :
    AEMeasurable a.value E.properμ := by
  have axis (M : S.Levi) (h : M < S.ambient) (ρ : E.families.disc M) :
      AEMeasurable a.value
        ((E.families.axis h.le).map (E.families.branch h.le ρ)) := by
    have hp := E.polish h.le
    have hs : StandardBorelSpace (L.RelativeTwists h.le) := standardBorel_of_polish
    have hc := (E.coordinates h.le).isClosedEmbedding.sigmaCompactSpace
    have hfin := (E.families.haar h.le).toIsFiniteMeasureOnCompacts
    have sf {α : Type} [MeasurableSpace α] (μ : Measure α) (_ : SigmaFinite μ) :
        SFinite μ := inferInstance
    have hsf := sf _ (SigmaFinite.of_isFiniteMeasureOnCompacts (E.families.axis h.le))
    let g (π : L.Rep S.ambient) := (a.value π : ℂ)
    have hg : ContinuousOn (g ∘ E.families.branch h.le ρ) (E.good h ρ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h₁ := continuous_sigma_iff.mp (E.continuous_multiplier H a)
        (⟨M,h⟩ : ↥(Set.Iio S.ambient))
      exact Complex.continuous_ofReal.comp (continuous_sigma_iff.mp h₁ ρ)
    have hgood := E.good_ae h ρ
    have hm := hg.aemeasurable₀ (NullMeasurableSet.of_compl
      (NullMeasurableSet.of_null (ae_iff.mp hgood)))
    rw [Measure.restrict_eq_self_of_ae_mem hgood] at hm
    have hgm := ScalarLocalization.descend (E.families.measurable h.le ρ) hm
    exact Complex.continuous_re.measurable.comp_aemeasurable hgm
  rw [properμ, ContinuousInduction.properMeasure]
  suffices ∀ (s : Finset S.Levi), S.ambient ∉ s →
      AEMeasurable a.value (∑ M ∈ s, E.families.part S.ambient M) from
    this _ (Finset.notMem_erase _ _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert M s hm ih =>
    intro hn
    rw [Finset.sum_insert hm]
    refine AEMeasurable.add_measure ?_ (ih (fun h => hn (Finset.mem_insert_of_mem h)))
    rw [InducingFamilies.part]
    split
    next h =>
      have hl := lt_of_le_of_ne h (fun he => hn (he ▸ Finset.mem_insert_self _ _))
      exact (AEMeasurable.sum_measure (axis M hl)).smul_measure _
    next => exact aemeasurable_zero_measure

def multiplierScalar (H : E.RegularTraces) (a : E.Multiplier) :
    Scalar E.properμ (E.ops.ordinary S.ambient) where
  value := (E.measurable_multiplier H a).mk a.value
  measurable := (E.measurable_multiplier H a).measurable_mk
  bounded := by
    obtain ⟨C, hC⟩ := a.bound
    refine ⟨C, ?_⟩
    filter_upwards [E.carrier.choose_spec.2.2, (E.measurable_multiplier H a).ae_eq_mk]
      with x hx he
    rw [← he]
    exact hC x (E.carrier.choose_spec.2.1 hx)
  acts := by
    intro f
    obtain ⟨g, hg⟩ := a.realizes f
    refine ⟨g, ?_⟩
    filter_upwards [E.carrier.choose_spec.2.2, (E.measurable_multiplier H a).ae_eq_mk]
      with x hx he
    rw [← he]
    exact hg x (E.carrier.choose_spec.2.1 hx)

variable (H : E.RegularTraces)
    (sep : ∀ π ∈ range E.label, ∀ τ ∈ range E.label, π ≠ τ →
      ∃ a : E.Multiplier, a.value π ≠ a.value τ)

include H sep in
theorem multipliers_separate :
    ∃ s : Set (L.Rep S.ambient),
      Separation E.properμ (E.ops.ordinary S.ambient) s
        (fun y : ↥(E.label ⁻¹' s) => E.label y.val) := by
  let R := {z : E.Parameters × E.Parameters | E.label z.1 ≠ E.label z.2}
  let O (a : E.Multiplier) := {z : E.Parameters × E.Parameters |
    a.value (E.label z.1) ≠ a.value (E.label z.2)}
  have ho (a : E.Multiplier) : IsOpen (O a) :=
    isOpen_ne_fun ((E.continuous_multiplier H a).comp continuous_fst)
      ((E.continuous_multiplier H a).comp continuous_snd)
  have hc : R ⊆ ⋃ a, O a := by
    intro z hz
    exact mem_iUnion.mpr (sep _ (mem_range_self z.1) _ (mem_range_self z.2) hz)
  obtain ⟨r, hr, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof R).elim_countable_subcover O ho hc
  have := hr.to_subtype
  have hall : ∀ᵐ π ∂E.properμ, π ∈ E.carrier.choose ∧
      ∀ a : r, a.val.value π = (E.multiplierScalar H a.val).value π :=
    E.carrier.choose_spec.2.2.and (ae_all_iff.mpr fun a =>
      (E.measurable_multiplier H a.val).ae_eq_mk)
  obtain ⟨b, hb, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  have good (π) (hπ : π ∈ bᶜ) : π ∈ range E.label ∧
      ∀ a : r, a.val.value π = (E.multiplierScalar H a.val).value π := by
    have he : π ∈ E.carrier.choose ∧
        ∀ a : r, a.val.value π = (E.multiplierScalar H a.val).value π :=
      Classical.byContradiction fun hn => hπ (hb hn)
    exact ⟨E.carrier.choose_spec.2.1 he.1, he.2⟩
  refine ⟨bᶜ, hm.compl, measure_eq_zero_iff_ae_notMem.mp hz, ?_, ?_, ?_⟩
  · intro π hπ
    obtain ⟨x,rfl⟩ := (good π hπ).1
    exact ⟨⟨x,hπ⟩, rfl⟩
  · intro π hπ
    obtain ⟨f,hf⟩ := H.detects π (good π hπ).1
    exact ⟨f, (H.continuous f).comp continuous_subtype_val, hf⟩
  · intro π hπ τ hτ hn
    obtain ⟨x,rfl⟩ := (good π hπ).1
    obtain ⟨y,rfl⟩ := (good τ hτ).1
    obtain ⟨a,ha,he⟩ := mem_iUnion₂.mp (hcover (show (x,y) ∈ R from hn))
    refine ⟨E.multiplierScalar H a, ?_, ?_⟩
    · refine ((E.continuous_multiplier H a).comp
        (continuous_subtype_val (p := fun z => z ∈ E.label ⁻¹' bᶜ))).congr ?_
      exact fun z => (good _ z.property).2 ⟨a,ha⟩
    · rw [← (good _ hπ).2 ⟨a,ha⟩, ← (good _ hτ).2 ⟨a,ha⟩]
      exact he

open LevelTranslations

local notation "J" => L.atLevi S.ambient
local notation "Z" => LevelTranslations.centre J

def centralOperator (z : Z) : Module.End ℂ (L.Tests S.ambient) :=
  translate J (B.group S.ambient).smooth (E.ops.measures S.ambient) z

omit [StandardBorelSpace (L.Rep S.ambient)] in
theorem central_trace (z : Z) (f : L.Tests S.ambient) (π : L.Rep S.ambient) :
    E.transform (E.centralOperator z f) π =
      (phase J π z : ℂ)⁻¹ * E.transform f π :=
  trace_translate J (B.group S.ambient).smooth (E.ops.measures S.ambient)
    z π (E.ops.traceable S.ambient π) f

/-- Taking real parts after multiplication by `1` or `I` detects both coordinates. -/
def centralMultiplier (z : Z) (c : ℂ) : E.Multiplier where
  value π := (c * (phase J π z : ℂ)).re
  bound := by
    refine ⟨‖c‖, fun π _ => (Complex.abs_re_le_norm _).trans ?_⟩
    rw [norm_mul, Circle.norm_coe, mul_one]
  realizes := by
    intro f
    refine ⟨(2 : ℂ)⁻¹ • (c • E.centralOperator z⁻¹ f + conj c • E.centralOperator z f),
      fun π _ => ?_⟩
    have hz : (phase J π z⁻¹ : ℂ) = (phase J π z : ℂ)⁻¹ := by
      rw [phase, phase, map_inv, Circle.coe_inv]
    have hconj : conj (phase J π z : ℂ) = (phase J π z : ℂ)⁻¹ :=
      (Circle.coe_inv_eq_conj _).symm.trans (Circle.coe_inv _)
    change E.ops.ordinary S.ambient π _ = _
    rw [map_smul, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    change (2 : ℂ)⁻¹ * (c * E.transform (E.centralOperator z⁻¹ f) π +
      conj c * E.transform (E.centralOperator z f) π) = _
    rw [E.central_trace, E.central_trace, hz, inv_inv, Complex.re_eq_add_conj, map_mul, hconj]
    ring

omit [StandardBorelSpace (L.Rep S.ambient)] in
theorem different_phase (z : Z) (π τ : L.Rep S.ambient)
    (hne : phase J π z ≠ phase J τ z) :
    ∃ a : E.Multiplier, a.value π ≠ a.value τ := by
  by_contra! he
  apply hne
  apply Subtype.ext
  apply Complex.ext
  · simpa [centralMultiplier] using he (E.centralMultiplier z 1)
  · simpa [centralMultiplier, Complex.mul_re] using he (E.centralMultiplier z Complex.I)

/-- The remaining separation problem concerns pairs with identical
characters on the centre of the full local group inside the height domain. -/
def FixedCharacterSeparation : Prop :=
  ∀ π ∈ range E.label, ∀ τ ∈ range E.label, π ≠ τ → (∀ z : Z, phase J π z = phase J τ z) →
    ∃ a : E.Multiplier, a.value π ≠ a.value τ

omit [StandardBorelSpace (L.Rep S.ambient)] in
theorem separate_central (h : E.FixedCharacterSeparation) :
    ∀ π ∈ range E.label, ∀ τ ∈ range E.label, π ≠ τ →
      ∃ a : E.Multiplier, a.value π ≠ a.value τ := by
  intro π hπ τ hτ hne
  by_cases hc : ∀ z : Z, phase J π z = phase J τ z
  · exact h π hπ τ hτ hne hc
  · obtain ⟨z,hz⟩ := not_forall.mp hc
    exact E.different_phase z π τ hz

def centralLocalization (H : E.RegularTraces) (h : E.FixedCharacterSeparation) :
    TestLocalization E.properμ E.transform :=
  E.localization (E.multipliers_separate H (E.separate_central h)).choose_spec.generators

omit [StandardBorelSpace (L.Rep S.ambient)] in
theorem sumBranches_of_weights (A : ContinuousInduction E.families S.ambient)
    (hw : ∀ M (h : M < S.ambient) (ρ : E.families.disc M),
      A.weight h.le ρ = E.outside.weight h.le ρ) (f : L.Tests S.ambient) :
    E.sumBranches A f = E.induced f := by
  let g (π : L.Rep S.ambient) := spectralCoefficient E.outside S.ambient π * E.transform f π
  have hi := integrable_finsetSum_measure.mp (E.integrable_proper f)
  rw [E.induced_integral, properμ, ContinuousInduction.properMeasure,
    integral_finsetSum_measure hi, sumBranches]
  refine Finset.sum_congr rfl fun M hM => ?_
  by_cases h : M ≤ S.ambient
  · have hl := lt_of_le_of_ne h (Finset.mem_erase.mp hM).1
    have hg := hi M hM
    rw [InducingFamilies.part, dite_eq_left h, integrable_smul_measure
      (S.measureWeight_ne_zero _ _) (S.measureWeight_ne_top _ _)] at hg
    rw [dite_eq_left h, InducingFamilies.part, dite_eq_left h, integral_smul_measure,
      LeviSystem.measureWeight_smul, E.families.integral_induced h hg]
    refine congrArg (S.weight S.ambient M * ·) (tsum_congr fun ρ => integral_congr_ae ?_)
    refine Filter.EventuallyEq.trans ?_ (E.families.inducedValue_ae h g ρ).symm
    filter_upwards [E.families.inducedValue_ae h (E.transform f) ρ, E.regular M h ρ]
      with ξ he hr
    exact congrArg₂ (· * ·) ((congrFun (hw M hl ρ) ξ).trans
      (E.outside.coefficient_regular hr).symm) he
  · simp [InducingFamilies.part, h]

theorem sumBranches_iff (H : E.RegularTraces) (h : E.FixedCharacterSeparation)
    (A : ContinuousInduction E.families S.ambient)
    (ha : ∀ {M : S.Levi} (k : M < S.ambient), A.Regular k.le)
    (hb : ∀ f, E.AbsoluteBranches A f)
    (hc : ∀ M (k : M < S.ambient) (ρ : E.families.disc M),
      Continuous (E.outside.weight k.le ρ)) :
    (∀ f, E.sumBranches A f = E.induced f) ↔
      ∀ M (k : M < S.ambient) (ρ : E.families.disc M),
        A.weight k.le ρ = E.outside.weight k.le ρ :=
  ⟨fun he M k ρ => E.weight_from_branches A ha (E.centralLocalization H h) hb he
    k ρ (hc M k ρ), E.sumBranches_of_weights A⟩

end Langlands.Stabilization.Ordinary.Spectral.UnitaryExpansion
