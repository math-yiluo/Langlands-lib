import Langlands.Endoscopy.GenericIntertwining.ComponentModel
import Mathlib.Analysis.Analytic.Constructions

/-! # Projection of Jacquet integrals to an open subgroup -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Component

open MeasureTheory Aubert.General Whittaker

universe g v w i

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {U H : Subgroup G} (hU : U ≤ H) (c : JacquetCell U) (hl : c.long ∈ H)
    (χ : U →* ℂˣ) {D : Parabolic G} (hN : D.N ≤ H)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- The same cell inside `H`, with measure pushed along the canonical identification. -/
def partCell (hU : U ≤ H) (c : JacquetCell U) (hl : c.long ∈ H) : JacquetCell (U.subgroupOf H) where
  opp := c.opp.subgroupOf H
  long := ⟨c.long,hl⟩
  domain := c.domain.subgroupOf H
  mem_domain n := c.mem_domain n.val
  le := Subgroup.comap_mono c.le
  μ := c.μ.map (subgroupOfContinuousEquiv (c.le.trans hU)).symm
  haar := by
    let := c.haar
    exact (subgroupOfContinuousEquiv (c.le.trans hU)).symm.isHaarMeasure_map c.μ

/-- View the character on the copy of its domain in the subgroup. -/
abbrev partChar (hU : U ≤ H) (χ : U →* ℂˣ) :=
  χ.comp (Subgroup.subgroupOfEquivOfLe hU).toMonoidHom

variable [LocallyCompactSpace H] (ho : IsOpen (H : Set G))

/-- Restriction and projection take the actual Jacquet integral to the integral
against the functional precomposed with the projection. -/
theorem project_integral {π : Representation ℂ D.M V} {σ : Representation ℂ (part hN).M W}
    (T : (leviPart hN π).IntertwiningMap σ) (ω : Module.Dual ℂ W) (f : D.sections π) (a : ℂ) :
    (partCell hU c hl).HasIntegral (partChar hU χ) (part hN) σ ω (project hN ho T f) a ↔
      c.HasIntegral χ D π (ω.comp T.toLinearMap) f a := by
  let e := (subgroupOfContinuousEquiv (c.le.trans hU)).symm.toHomeomorph.toMeasurableEquiv
  let F : c.domain.subgroupOf H → ℂ := (partCell hU c hl).integrand (partChar hU χ) (part hN) σ ω (project hN ho T f)
  change (Integrable F (c.μ.map e) ∧ (∫ n, F n ∂c.μ.map e) = a) ↔ _
  rw [integrable_map_equiv, integral_map_equiv]
  rfl

variable {ι : Type i} [Fintype ι]

/-- Add projected Jacquet integrals. No multiplicity-one assumption on the full group. -/
theorem project_sum {π : Representation ℂ D.M V} {σ : ι → Representation ℂ (part hN).M W}
    (T : ∀ i, (leviPart hN π).IntertwiningMap (σ i)) (ω : ι → Module.Dual ℂ W)
    (f : D.sections π) (a : ι → ℂ)
    (ha : ∀ i, (partCell hU c hl).HasIntegral (partChar hU χ) (part hN) (σ i) (ω i)
      (project hN ho (T i) f) (a i)) :
    c.HasIntegral χ D π (∑ i, (ω i).comp (T i).toLinearMap) f (∑ i, a i) := by
  let F := fun i => c.integrand χ D π ((ω i).comp (T i).toLinearMap) f
  have h (i : ι) := (project_integral hU c hl χ hN ho (T i) (ω i) f (a i)).mp (ha i)
  have hi (i : ι) (_ : i ∈ Finset.univ) : Integrable (F i) c.μ := (h i).1
  have heq : c.integrand χ D π (∑ i, (ω i).comp (T i).toLinearMap) f = fun n => ∑ i, F i n := by
    funext n
    simp only [F, JacquetCell.integrand, LinearMap.sum_apply, Finset.sum_mul]
  unfold JacquetCell.HasIntegral
  rw [heq, integral_finsetSum _ hi]
  exact ⟨integrable_finsetSum _ hi, Finset.sum_congr rfl fun i _ => (h i).2⟩

variable {K : Subgroup G} {π : ℂ → Representation ℂ D.M V}
    {σ : ι → ℂ → Representation ℂ (part hN).M W}
    (T : ∀ i z, (leviPart hN (π z)).IntertwiningMap (σ i z))
    (hT : ∀ i z, (T i z).toLinearMap = (T i 0).toLinearMap)
    {ω : Module.Dual ℂ V} {ω' : ι → Module.Dual ℂ W}
    (hsum : ω = ∑ i, (ω' i).comp (T i 0).toLinearMap)
    {Ω : ∀ z, functionals U χ (D.ind (π z))}
    {Ω' : ∀ i z, functionals (U.subgroupOf H) (partChar hU χ) ((part hN).ind (σ i z))}
    {S A : Set ℂ}
    (h : c.Continues χ D K π ω Ω S A)
    (h' : ∀ i, (partCell hU c hl).Continues (partChar hU χ) (part hN)
      (K.subgroupOf H) (σ i) (ω' i) (Ω' i) S A)

include hT hsum h h' in
/-- Equality on flat families throughout the continuation domain. -/
theorem project_continues {f : ∀ z, D.sections (π z)} (hf : Flat D K π f) {z : ℂ} (hz : z ∈ S) :
    (Ω z).val (f z) = ∑ i, (Ω' i z).val (project hN ho (T i z) (f z)) := by
  let b := fun (i : ι) (z : ℂ) => (Ω' i z).val (project hN ho (T i z) (f z))
  have hb : AnalyticOnNhd ℂ (fun z => ∑ i, b i z) S :=
    Finset.analyticOnNhd_fun_sum Finset.univ fun i _ =>
      (h' i).analytic _ (project_flat hN ho (T i) (hT i) hf)
  obtain ⟨a,ha⟩ := h.nonempty
  apply (h.analytic f hf).eqOn_of_preconnected_of_eventuallyEq hb h.connected (h.region ha) _ hz
  filter_upwards [h.openRegion.mem_nhds ha] with t ht
  have he : ω = ∑ i, (ω' i).comp (T i t).toLinearMap := by
    simp only [hT, hsum]
  have hi := h.integral t ht (f t)
  rw [he] at hi
  exact hi.2.symm.trans (project_sum hU c hl χ hN ho (fun i => T i t) ω' (f t)
    (fun i => b i t) (fun i => (h' i).integral t ht _)).2

include hT hsum h h' in
/-- At zero the lifting property in `Continues` suffices for all vectors. -/
theorem project_zero (f₀ : D.sections (π 0)) :
    (Ω 0).val f₀ = ∑ i, (Ω' i 0).val (project hN ho (T i 0) f₀) := by
  obtain ⟨f,hf,rfl⟩ := h.lifts f₀
  exact project_continues hU c hl χ hN ho T hT hsum h h' hf h.zero

end Langlands.Endoscopy.GenericIntertwining.Component
