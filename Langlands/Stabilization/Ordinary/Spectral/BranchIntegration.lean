import Langlands.Stabilization.Ordinary.Spectral.RegularParameters

/-! From absolutely convergent integrals on proper axes to pointwise inducing weights. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000

open MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral

namespace ScalarLocalization

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
  [StandardBorelSpace Y] [StandardBorelSpace X] {μ : Measure Y} [SFinite μ]

/-- Descend measurability through a possibly many-to-one parameter map. -/
theorem descend {p : Y → X} (hp : AEMeasurable p μ) {g : X → ℂ}
    (hg : AEMeasurable (g ∘ p) μ) : AEMeasurable g (μ.map p) := by
  let q (y : Y) := (p y, g (p y))
  have hq : AEMeasurable q μ := hp.prodMk hg
  obtain ⟨s, hs, hi, ha⟩ := image_full hq (s := Set.univ) (ae_of_all _ fun _ => trivial)
  have hgraph (z : s) : g z.val.1 = z.val.2 := by
    obtain ⟨y, _, hy⟩ := hi z.property
    rw [← hy]
  have := hs.standardBorel
  let i (z : s) : X := z.val.1
  have hm : Measurable i := measurable_fst.comp measurable_subtype_coe
  have he : MeasurableEmbedding i := hm.measurableEmbedding (by
    intro a b h
    exact Subtype.ext (Prod.ext h ((hgraph a).symm.trans
      ((congrArg g h).trans (hgraph b)))))
  obtain ⟨G, hG, hGi⟩ := he.exists_measurable_extend
    (measurable_snd.comp (measurable_subtype_coe (p := fun z => z ∈ s))) (fun _ => ⟨0⟩)
  have hc : ∀ᵐ x ∂μ.map p, x ∈ Set.range i := by
    apply (ae_map_iff hp he.measurableSet_range).mpr
    filter_upwards [ae_of_ae_map hq ha] with y hy using ⟨⟨q y, hy⟩, rfl⟩
  refine ⟨G, hG, ?_⟩
  filter_upwards [hc] with x hx
  obtain ⟨z, rfl⟩ := hx
  exact (hgraph z).trans (congrFun hGi z).symm

theorem integrable_image {p : Y → X} (hp : AEMeasurable p μ) {g : X → ℂ}
    (hg : Integrable (g ∘ p) μ) : Integrable g (μ.map p) :=
  (integrable_map_measure (descend hp hg.aemeasurable).aestronglyMeasurable hp).mpr hg

end ScalarLocalization

namespace UnitaryExpansion

open LeviInputs.Level ContinuousInduction
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel

universe w u v
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {Q : B.Spectra.{u}} {t : ℝ}
    (E : UnitaryExpansion.{w,u,v} L Q t)
    (A : ContinuousInduction E.families S.ambient) {M : S.Levi}

def branchTerm (f : L.Tests S.ambient) (h : M ≤ S.ambient) (ρ : E.families.disc M)
    (ξ : L.RelativeTwists h) : ℂ :=
  A.weight h ρ ξ * E.families.inducedValue h (E.transform f) ρ ξ

def sumBranches (f : L.Tests S.ambient) : ℂ :=
  ∑ M ∈ Finset.univ.erase S.ambient, if h : M ≤ S.ambient then
    S.weight S.ambient M * ∑' ρ : E.families.disc M,
      ∫ ξ, E.branchTerm A f h ρ ξ ∂E.families.axis h else 0

def AbsoluteBranches (f : L.Tests S.ambient) : Prop :=
  ∀ (M : S.Levi) (h : M < S.ambient),
    (∀ ρ : E.families.disc M, Integrable (E.branchTerm A f h.le ρ) (E.families.axis h.le)) ∧
      Summable (fun ρ : E.families.disc M =>
        ∫ ξ, ‖E.branchTerm A f h.le ρ ξ‖ ∂E.families.axis h.le)

def density (f : L.Tests S.ambient) (π : L.Rep S.ambient) : ℂ :=
  A.coefficient π * E.transform f π

theorem pullback (f : L.Tests S.ambient) (h : M ≤ S.ambient) (ρ : E.families.disc M)
    (ha : A.Regular h) :
    E.density A f ∘ E.families.branch h ρ =ᵐ[E.families.axis h] E.branchTerm A f h ρ := by
  filter_upwards [A.generic h ρ ha, E.families.inducedValue_ae h (E.transform f) ρ]
    with ξ hx hy using congrArg₂ (· * ·) hx hy.symm

variable [StandardBorelSpace (L.Rep S.ambient)]

private theorem axis_integrable (f : L.Tests S.ambient) (h : M < S.ambient)
    (ha : A.Regular h.le) (hb : E.AbsoluteBranches A f) :
    Integrable (E.density A f) (E.families.induced h.le) := by
  have hp := E.polish h.le
  have hstd : StandardBorelSpace (L.RelativeTwists h.le) := standardBorel_of_polish
  have hc := (E.coordinates h.le).isClosedEmbedding.sigmaCompactSpace
  have hfin := (E.families.haar h.le).toIsFiniteMeasureOnCompacts
  have sf {α : Type} [MeasurableSpace α] (μ : Measure α) (_ : SigmaFinite μ) :
      SFinite μ := inferInstance
  have hsf := sf _ (SigmaFinite.of_isFiniteMeasureOnCompacts (E.families.axis h.le))
  have hi (ρ : E.families.disc M) :
      Integrable (E.density A f) ((E.families.axis h.le).map (E.families.branch h.le ρ)) :=
    ScalarLocalization.integrable_image (E.families.measurable h.le ρ)
      (((hb M h).1 ρ).congr (E.pullback A f h.le ρ ha).symm)
  rw [InducingFamilies.induced, integrable_sum_measure_iff]
  refine ⟨hi, (hb M h).2.congr fun ρ => ?_⟩
  rw [integral_map (E.families.measurable h.le ρ) (hi ρ).norm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [E.pullback A f h.le ρ ha] with ξ hx using congrArg norm hx.symm

variable (ha : ∀ {M : S.Levi} (h : M < S.ambient), A.Regular h.le)
include ha

theorem integrate_branches (f : L.Tests S.ambient) (hb : E.AbsoluteBranches A f) :
    Integrable (E.density A f) E.properμ ∧
      (∫ π, E.density A f π ∂E.properμ) = E.sumBranches A f := by
  have hi (M : S.Levi) (hm : M ∈ Finset.univ.erase S.ambient) :
      Integrable (E.density A f) (E.families.part S.ambient M) := by
    rw [InducingFamilies.part]
    split
    next h =>
      have hl := lt_of_le_of_ne h (Finset.mem_erase.mp hm).1
      exact (E.axis_integrable A f hl (ha hl) hb).smul_measure (S.measureWeight_ne_top _ _)
    next => simp
  rw [properμ, properMeasure]
  refine ⟨integrable_finsetSum_measure.mpr hi, ?_⟩
  rw [integral_finsetSum_measure hi, sumBranches]
  refine Finset.sum_congr rfl fun M hm => ?_
  by_cases h : M ≤ S.ambient
  · have hl := lt_of_le_of_ne h (Finset.mem_erase.mp hm).1
    rw [InducingFamilies.part, dite_eq_left h, dite_eq_left h, integral_smul_measure,
      LeviSystem.measureWeight_smul, E.families.integral_induced h
        (E.axis_integrable A f hl (ha hl) hb)]
    refine congrArg (S.weight S.ambient M * ·) (tsum_congr fun ρ => integral_congr_ae ?_)
    exact (E.families.inducedValue_ae h (E.density A f) ρ).trans (E.pullback A f h ρ (ha hl))
  · simp [InducingFamilies.part, h]

variable (cut : TestLocalization E.properμ E.transform)
    (hb : ∀ f, E.AbsoluteBranches A f)
    (he : ∀ f, E.sumBranches A f = E.induced f)

include hb he in
theorem coefficients_ae (loc : TestLocalization E.properμ E.transform)
    (h : M < S.ambient) :
    A.coefficient =ᵐ[E.families.induced h.le] spectralCoefficient E.outside S.ambient := by
  have hg : ∀ᵐ π ∂E.properμ, A.coefficient π = spectralCoefficient E.outside S.ambient π :=
    loc.separate (a := A.coefficient) (b := spectralCoefficient E.outside S.ambient)
      (fun f => (E.integrate_branches A ha f (hb f)).1) E.integrable_proper
      (fun f => (E.integrate_branches A ha f (hb f)).2.trans
        ((he f).trans (E.induced_integral f)))
  rw [properμ, properMeasure, ae_finsetSum_measure_iff] at hg
  have hi := hg M (Finset.mem_erase.mpr ⟨h.ne, Finset.mem_univ _⟩)
  rw [InducingFamilies.part, dite_eq_left h.le, ae_iff, Measure.smul_apply,
    smul_eq_mul, mul_eq_zero] at hi
  exact ae_iff.mpr (hi.resolve_left (S.measureWeight_ne_zero _ _))

include cut hb he in
/-- On one proper axis, continuity of the ordinary weight on that axis suffices. -/
theorem weight_from_branches (h : M < S.ambient) (ρ : E.families.disc M)
    (hc : Continuous (E.outside.weight h.le ρ)) :
    A.weight h.le ρ = E.outside.weight h.le ρ := by
  have := E.families.haar h.le
  have hg : ∀ᵐ π ∂E.families.induced h.le,
      A.coefficient π = spectralCoefficient E.outside S.ambient π :=
    E.coefficients_ae A ha hb he cut h
  rw [InducingFamilies.induced, Measure.ae_sum_iff] at hg
  refine Measure.eq_of_ae_eq (μ := E.families.axis h.le) ?_ (A.continuous h.le ρ) hc
  filter_upwards [A.generic h.le ρ (ha h), ae_of_ae_map (E.families.measurable h.le ρ)
    (hg ρ), E.regular M h.le ρ] with ξ hξ hπ hr
  exact hξ.symm.trans (hπ.trans (E.outside.coefficient_regular hr))

variable (H : E.SeparationOnOrbits)
    (models : ∀ M < S.ambient, ∀ ρ : E.families.disc M,
      FibreModel (E.labels.labels M) (E.labels.classes M ρ))
    (profiles : ∀ M < S.ambient, (E.labels.component M).FiniteProfiles t)
include H models profiles hb he

/-- Only the proper measure is used to recover the weights. The restriction
to proper occurrences is taken after recovery. -/
theorem recover_branches : A.proper = E.difference := by
  let O := ordinary E.outside models profiles
  have hr {M : S.Levi} (h : M < S.ambient) : A.Regular h.le ∧ O.Regular h.le :=
    ⟨ha h, ordinary_regular E.outside models profiles h.le (E.regular M h.le)⟩
  have hg {M : S.Levi} (h : M < S.ambient) :
      A.coefficient =ᵐ[E.families.induced h.le] O.coefficient :=
    E.coefficients_ae A ha hb he (E.localized H) h
  funext π
  rw [A.proper_eq O hr hg π]
  by_cases hπ : π ∈ E.families.disc S.ambient
  · have := E.finite_at_disc π hπ
    exact ordinary_proper E.outside models profiles π
  · rw [O.off_diagonal π hπ, difference, InducingSum.diagonal, dite_eq_right hπ, sub_zero]
    rfl

theorem restore_discrete (π : L.Rep S.ambient) {X : Type*} {d : X → ℂ}
    (hd : InducingSum.DiagonalMatch E.labels S.ambient π d) :
    (∑' σ, d σ) + A.proper π = spectralCoefficient E.outside S.ambient π := by
  rw [InducingSum.diagonal_eq S.ambient π hd,
    E.recover_branches A ha hb he H models profiles, difference, add_sub_cancel]

end UnitaryExpansion
end Langlands.Stabilization.Ordinary.Spectral
