import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProductEquiv
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplementHaar

/-! # Right invariant measures and multiplication charts -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive MeasureTheory MeasureTheory.Measure
open scoped NNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open QuotientIntegration

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {a : WeylLift P Q} {b : WeylLift Q S} {c : WeylLift P S}

namespace Product

variable (p : Product a b c)

/-- Right multiplication by `n` in the second radical gives a right translation
on the second domain, followed by a fiberwise right translation on the first. -/
theorem chart_translate (n : radical S) (y : b.domain) :
    ∃ q : radical Q, ∀ x : a.domain,
      p.chart (rightTranslate a.intersection q x, rightTranslate b.intersection n y) =
        rightTranslate c.intersection n (p.chart (x, y)) := by
  let y' := rightTranslate b.intersection n y
  have ev : (Quotient.mk _ (p.v y') : b.domain) = Quotient.mk _ (p.v y * n) := by
    rw [p.section_v, ← rightTranslate_mk, p.section_v]
  let q : radical Q := ⟨_, (b.class_eq_iff _ _).mp ev⟩
  refine ⟨q, fun x => ?_⟩
  let x' := rightTranslate a.intersection q x
  have eu : (Quotient.mk _ (p.u x') : a.domain) = Quotient.mk _ (p.u x * q) := by
    rw [p.section_u, ← rightTranslate_mk, p.section_u]
  have hu := (a.class_eq_iff _ _).mp eu
  have hz := P.leviSubgroup.inv_mem p.z.property.1
  apply (c.class_eq_iff _ _).mpr
  apply P.coverN_id.ge
  change c.rep⁻¹ * ((b.rep * (p.u x : G) * b.rep⁻¹ * (p.v y : G) * (n : G)) *
    (b.rep * (p.u x' : G) * b.rep⁻¹ * (p.v y' : G))⁻¹) * c.rep ∈ _
  rw [p.rep]
  convert P.conj_mem_nilradicalSubgroup hz (P.coverN_id.le hu) using 1
  simp only [q, Subgroup.coe_mul]
  group

theorem map_prod_right [MeasurableSpace a.domain] [BorelSpace a.domain]
    [MeasurableSpace b.domain] [BorelSpace b.domain]
    [MeasurableSpace c.domain] [BorelSpace c.domain]
    {μ : Measure a.domain} {η : Measure b.domain} [SFinite μ] [SFinite η]
    (hp : Measurable p.chart)
    (hm : ∀ q : radical Q, MeasurePreserving (rightTranslate a.intersection q) μ μ)
    (he : ∀ n : radical S, MeasurePreserving (rightTranslate b.intersection n) η η)
    (n : radical S) :
    MeasurePreserving (rightTranslate c.intersection n) ((μ.prod η).map p.chart)
      ((μ.prod η).map p.chart) := by
  have ht := (rightTranslate c.intersection n).measurable
  refine ⟨ht, ?_⟩
  ext s hs
  rw [Measure.map_apply ht hs, Measure.map_apply hp (ht hs), Measure.map_apply hp hs,
    Measure.prod_apply_symm (hp (ht hs)), Measure.prod_apply_symm (hp hs),
    ← (he n).lintegral_comp_emb (rightTranslate b.intersection n).measurableEmbedding
      (fun y => μ ((fun x => (x, y)) ⁻¹' p.chart ⁻¹' s))]
  apply lintegral_congr
  intro y
  obtain ⟨q, hq⟩ := p.chart_translate n y
  let f (x : a.domain) := p.chart (x, rightTranslate b.intersection n y)
  have hf : Measurable f := hp.comp (measurable_id.prodMk measurable_const)
  have eq : (fun x => (x, y)) ⁻¹' (p.chart ⁻¹' (rightTranslate c.intersection n ⁻¹' s)) =
      rightTranslate a.intersection q ⁻¹' (f ⁻¹' s) := by
    ext x
    change rightTranslate c.intersection n (p.chart (x,y)) ∈ s ↔ f _ ∈ s
    rw [← hq x]
  rw [eq, (hm q).measure_preimage (hf hs).nullMeasurableSet]
  rfl

end Product

namespace WeylLift.NoCancellation

variable (h : a.NoCancellation b) (ha : a.HasOppositeRepresentatives)
  (hb : b.HasOppositeRepresentatives) (z : P.zeroLeviSubgroup)
  (hz : c.rep = b.rep * a.rep * (z : G))

theorem continuous_representative : Continuous (h.representative ha hb z hz) := by
  have hu := (a.complementHomeomorph ha).symm.continuous.comp
    (continuous_fst : Continuous (Prod.fst : a.domain × b.domain → _))
  have hv := (b.complementHomeomorph hb).symm.continuous.comp
    (continuous_snd : Continuous (Prod.snd : a.domain × b.domain → _))
  exact (((continuous_const.mul hu.subtype_val.subtype_val).mul continuous_const).mul
    hv.subtype_val.subtype_val).subtype_mk _

theorem continuous_productEquiv_symm : Continuous (h.productEquiv ha hb z hz).symm := by
  let e := h.productEquiv ha hb z hz
  let p := h.product ha hb z hz
  let f := h.representative ha hb z hz
  let hc := h.hasOppositeRepresentatives ha hb z hz
  have hf : Continuous (fun t => f (e.symm t)) := by
    have eq : (fun t => f (e.symm t)) = fun t => ((c.complementHomeomorph hc).symm t).val := by
      funext t
      have he : (⟨f (e.symm t), h.representative_mem ha hb z hz _⟩ : c.complement) =
          (c.complementHomeomorph hc).symm t := by
        apply (c.complementHomeomorph hc).injective
        rw [Homeomorph.apply_symm_apply]
        exact e.apply_symm_apply t
      exact congrArg Subtype.val he
    rw [eq]
    exact (c.complementHomeomorph hc).symm.continuous.subtype_val
  have hy : Continuous (fun t => (e.symm t).2) := by
    rw [show (fun t => (e.symm t).2) = leftQuotientMap b.intersection ∘ (fun t => f (e.symm t))
      from funext fun t => (h.representative_class ha hb z hz (e.symm t)).symm]
    exact (leftQuotient_isOpenQuotientMap b.intersection).continuous.comp hf
  have hv := ((b.complementHomeomorph hb).symm.continuous.comp hy).subtype_val.subtype_val
  have hu : Continuous (fun t => p.u (e.symm t).1) := by
    have he : (fun t => (p.u (e.symm t).1 : G)) = fun t =>
        b.rep⁻¹ * (f (e.symm t) : G) * (p.v (e.symm t).2 : G)⁻¹ * b.rep := by
      funext t
      change _ = b.rep⁻¹ * (b.rep * (p.u (e.symm t).1 : G) * b.rep⁻¹ *
        (p.v (e.symm t).2 : G)) * (p.v (e.symm t).2 : G)⁻¹ * b.rep
      group
    apply continuous_induced_rng.mpr
    change Continuous (fun t => (p.u (e.symm t).1 : G))
    rw [he]
    exact ((continuous_const.mul hf.subtype_val).mul hv.inv).mul continuous_const
  have hx : Continuous (fun t => (e.symm t).1) := by
    have hx' := (leftQuotient_isOpenQuotientMap a.intersection).continuous.comp hu
    simpa only [Function.comp_def, leftQuotientMap_apply, p.section_u] using hx'
  exact hx.prodMk hy

/-- The length-additive chart, with the quotient topologies on all three domains. -/
def productHomeomorph : a.domain × b.domain ≃ₜ c.domain where
  toEquiv := h.productEquiv ha hb z hz
  continuous_toFun := (leftQuotient_isOpenQuotientMap c.intersection).continuous.comp
    (h.continuous_representative ha hb z hz)
  continuous_invFun := h.continuous_productEquiv_symm ha hb z hz

theorem measurePreserving_smul [MeasurableSpace a.domain] [BorelSpace a.domain]
    [MeasurableSpace b.domain] [BorelSpace b.domain]
    [MeasurableSpace c.domain] [BorelSpace c.domain]
    {μ : Measure a.domain} {η : Measure b.domain} {ξ : Measure c.domain}
    [SFinite μ] [SFinite η] [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η]
    [IsFiniteMeasureOnCompacts ξ]
    (hm : ∀ q : radical Q, MeasurePreserving (rightTranslate a.intersection q) μ μ) (hμ : μ ≠ 0)
    (he : ∀ n : radical S, MeasurePreserving (rightTranslate b.intersection n) η η) (hη : η ≠ 0)
    (hd : ∀ n : radical S, MeasurePreserving (rightTranslate c.intersection n) ξ ξ) (hξ : ξ ≠ 0) :
    ∃ r : ℝ≥0, 0 < r ∧ MeasurePreserving (h.product ha hb z hz).chart (μ.prod η) (r • ξ) := by
  have := a.countableBase_domain
  have := b.countableBase_domain
  let p := h.product ha hb z hz
  let e := h.productHomeomorph ha hb z hz
  have hp : Measurable p.chart := e.measurable
  have : IsFiniteMeasureOnCompacts ((μ.prod η).map p.chart) :=
    IsFiniteMeasureOnCompacts.map (μ.prod η) e
  have hne : (μ.prod η).map p.chart ≠ 0 := by
    rw [Measure.map_ne_zero_iff hp.aemeasurable, ← measure_univ_ne_zero,
      ← Set.univ_prod_univ, Measure.prod_prod]
    exact mul_ne_zero (measure_univ_ne_zero.mpr hμ) (measure_univ_ne_zero.mpr hη)
  obtain ⟨r, hr, hr'⟩ := c.measure_eq_smul (h.hasOppositeRepresentatives ha hb z hz)
    (p.map_prod_right hp hm he) hne hd hξ
  exact ⟨r, hr, hp, hr'⟩

end WeylLift.NoCancellation
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
