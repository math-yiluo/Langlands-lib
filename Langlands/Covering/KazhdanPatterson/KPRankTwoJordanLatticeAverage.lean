import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanAdeleReduction
import Langlands.Global.RankinSelberg.AdelicDiagonalUnipotentModulus
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.PrincipalAdelesDiscreteProof
import Langlands.Global.LeftCosetHeightPeriodization

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RankinSelbergGlobal.AdelicDiagonalUnipotentModulus
open Filter Set
open scoped _root_.Topology NNReal ENNReal Classical

variable (F : Type) [Field F] [NumberField F]
local notation "A" => Adeles F
local notation "d" => Global.diagonal F
local notation "v" => IdeleAbsoluteValue.full F
local notation "P" => principalAdeles F

private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩

private def principalEquiv : F ≃ (↥P) :=
  Equiv.ofInjective (d) (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F)

private local instance : Countable (↥(principalAdeles F)) :=
  (principalEquiv F).surjective.countable

/-- An additive Haar measure of covolume one and a measurable fundamental domain. -/
theorem exists_jordanAdeleHaar : ∃ (μ : Measure A) (D : Set A),
    IsAddHaarMeasure μ ∧ IsAddFundamentalDomain P D μ ∧ μ D = 1 := by
  let : MeasurableSpace (Multiplicative A) := borel _
  have : BorelSpace (Multiplicative A) := ⟨rfl⟩
  have : SecondCountableTopology (Multiplicative A) := adeles_secondCountableTopology F
  have : DiscreteTopology (P) := principalAdeles_discreteTopology F
  have hP : IsDiscrete ((P).toSubgroup : Set (Multiplicative A)) := ⟨‹DiscreteTopology (P)›⟩
  obtain ⟨C,hC,hcover⟩ := exists_isCompact_algebraMap_add_mem F
  have hC' : @MeasurableSet (Multiplicative A) _ C := hC.measurableSet
  obtain ⟨D',hD,hsub,huniq⟩ := LeftCosetSpace.exists_measurable_fundamentalDomain_subset
    (P).toSubgroup hP hC' (by
      intro x
      obtain ⟨q,hq⟩ := hcover x.toAdd
      exact ⟨principalEquiv F q,hq⟩)
  let D : Set A := D'
  have hm : MeasurableSet D := hD
  let ν : Measure A := addHaar
  have hd : ∀ μ : Measure A, IsAddFundamentalDomain P D μ := fun μ =>
    IsAddFundamentalDomain.mk' hm.nullMeasurableSet huniq
  have h₁ := (hd ν).measure_ne_zero (NeZero.ne ν)
  have h₂ : ν D ≠ ⊤ := (measure_mono (show D ⊆ C from hsub) |>.trans_lt hC.measure_lt_top).ne
  refine ⟨(ν D)⁻¹ • ν,D,IsAddHaarMeasure.smul ν (ENNReal.inv_ne_zero.mpr h₂)
    (ENNReal.inv_ne_top.mpr h₁),hd _,?_⟩
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h₁ h₂]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The additive period of a test dilated by an idèle. -/
def jordanLatticeSum (f : A → E) (t : Ideles F) (x : A) : E :=
  ∑' q : F, f (t.val * (d q + x))

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem summable_jordanLatticeSum {f : A → E} (hf : HasCompactSupport f)
    (t : Ideles F) (x : A) : Summable (fun q : F => f (t.val * (d q + x))) := by
  have : DiscreteTopology (P) := principalAdeles_discreteTopology F
  have hP : IsDiscrete (P : Set A) := ⟨inferInstance⟩
  let e := (Homeomorph.addRight x).trans (ContinuousAddEquiv.mulLeft t).toHomeomorph
  have h : IsCompact (tsupport (f ∘ e)) := hf.comp_homeomorph e
  have hfin := (h.inter_right (principalAdeles_isClosed F)).finite (hP.mono inter_subset_right)
  apply summable_of_hasFiniteSupport
  refine (hfin.preimage (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F).injOn).subset fun q hq => ?_
  exact ⟨subset_tsupport (f ∘ e) hq,⟨q,rfl⟩⟩

private theorem principal_average (μ : Measure A) [IsAddHaarMeasure μ]
    {D : Set A} (hD : IsAddFundamentalDomain P D μ) {g : A → E} (hg : Integrable g μ) :
    IntegrableOn (fun x => ∑' q : F, g (d q + x)) D μ ∧
    (∫ x in D, ∑' q : F, g (d q + x) ∂μ) = ∫ y, g y ∂μ := by
  have he : (fun x => ∑' q : F, g (d q + x)) = (fun x => ∑' q : P, g (q.val + x)) :=
    funext fun x => (principalEquiv F).tsum_eq (fun q => g (q.val + x))
  rw [he]
  have hm (q : P) : AEStronglyMeasurable (fun x => g (q.val + x)) (μ.restrict D) :=
    ((measurePreserving_add_left μ q.val).integrable_comp_of_integrable hg).aestronglyMeasurable.restrict
  have hs : (∑' q : P, ∫⁻ x in D, ‖g (q.val + x)‖ₑ ∂μ) ≠ ⊤ := by
    change (∑' q : P, ∫⁻ x in D, ‖g (q +ᵥ x)‖ₑ ∂μ) ≠ ⊤
    rw [← hD.lintegral_eq_tsum'' (fun x => ‖g x‖ₑ)]
    exact hg.hasFiniteIntegral.ne
  constructor
  · refine ⟨AEStronglyMeasurable.tsum hm,?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) ?_
    rw [lintegral_tsum (fun q => (hm q).enorm)]
    exact lt_top_iff_ne_top.mpr hs
  · rw [integral_tsum hm hs]
    exact (hD.integral_eq_tsum'' g hg).symm

/-- The mean of the lattice sum is the additive integral divided by the idèle norm. -/
theorem jordanLatticeSum_average (μ : Measure A) [IsAddHaarMeasure μ]
    {D : Set A} (hD : IsAddFundamentalDomain P D μ) {f : A → E} (hf : Continuous f)
    (hc : HasCompactSupport f) (t : Ideles F) :
    IntegrableOn (jordanLatticeSum F f t) D μ ∧
    ((v t : ℝ≥0) : ℝ) • (∫ x in D, jordanLatticeSum F f t x ∂μ) = ∫ y, f y ∂μ := by
  have : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  let e := ContinuousAddEquiv.mulLeft t
  have hi : Integrable (f ∘ e) μ := (hf.comp e.continuous).integrable_of_hasCompactSupport
    (hc.comp_homeomorph e.toHomeomorph)
  obtain ⟨hint,havg⟩ := principal_average F μ hD hi
  refine ⟨hint,?_⟩
  have hs := addEquivAddHaarChar_smul_map μ e
  rw [addEquivAddHaarChar_mulLeft_eq_full F] at hs
  have he := congrArg (fun ν => ∫ y, f y ∂ν) hs
  rw [integral_smul_nnreal_measure,integral_map (φ := (e : A → A)) e.continuous.measurable.aemeasurable
    hf.aestronglyMeasurable,NNReal.smul_def] at he
  exact (congrArg (((v t : ℝ≥0) : ℝ) • ·) havg).trans he

end Langlands.KazhdanPatterson.RankTwoMoments
