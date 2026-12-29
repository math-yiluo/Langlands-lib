import Langlands.Endoscopy.CoTempered.FlagRadical
import Langlands.Endoscopy.CoTempered.RadicalCoordinatesProof
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Calibration of a standard integral by one compact mass -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MeasureTheory MeasureTheory.Measure QuotientIntegration
open scoped NNReal ENNReal

universe g r m
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace StandardIntegral

section Measure
variable {N Q : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]

/-- The test set can be any measurable set of finite positive volume. -/
theorem map_eq_of_mass (e : N ≃ₜ Q) (μ : Measure N) (ν : Measure Q)
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    (ht : ∀ y : N, ∃ T : Q → Q, MeasurePreserving T ν ν ∧ ∀ x, e (x * y) = T (e x))
    {S : Set Q} (hS : MeasurableSet S) (hn : ν S ≠ 0) (hf : ν S ≠ ⊤)
    (hm : μ (e ⁻¹' S) = ν S) : μ.map e = ν := by
  let ρ := ν.map e.symm
  have : ρ.IsOpenPosMeasure := e.symm.continuous.isOpenPosMeasure_map e.symm.surjective
  have : IsFiniteMeasureOnCompacts ρ := IsFiniteMeasureOnCompacts.map ν e.symm
  have : ρ.IsMulRightInvariant := by
    constructor
    intro y
    obtain ⟨T,hT,he⟩ := ht y
    have hcomp : (fun x : N => x * y) ∘ e.symm = e.symm ∘ T := by
      funext u
      apply e.injective
      simp only [Function.comp_apply, he, e.apply_symm_apply]
    change (ν.map e.symm).map (fun x : N => x * y) = ν.map e.symm
    have hm' : Measurable (fun x : N => x * y) := (continuous_id.mul continuous_const).measurable
    rw [Measure.map_map hm' e.symm.measurable, hcomp,
      ← Measure.map_map e.symm.measurable hT.measurable, hT.map_eq]
  obtain ⟨a,_,ha⟩ := exists_eq_smul_of_isMulRightInvariant ρ μ
  have hi : ρ.map e = ν := by
    rw [show ρ = ν.map e.symm from rfl, Measure.map_map e.measurable e.symm.measurable,
      show (e : N → Q) ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
  have h : μ.map e = a • ν := by
    rw [ha, Measure.map_smul _ e.measurable.aemeasurable, hi]
  have hs : (a : ℝ≥0∞) * ν S = 1 * ν S := by
    have eq := congrArg (fun η : Measure Q => η S) h
    change μ.map e S = (a • ν) S at eq
    rw [Measure.map_apply e.measurable hS, hm, Measure.smul_apply, ENNReal.smul_def,
      smul_eq_mul] at eq
    rw [one_mul, ← eq]
  have h₁ : a = 1 := ENNReal.coe_injective ((ENNReal.mul_left_inj hn hf).mp hs)
  rwa [h₁, one_smul] at h

end Measure

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {N : Subgroup G} {D E : Parabolic G} {w : Lift D E}
  {π : SmoothRep.{0,g,r} ℂ D.M} (J : StandardIntegral w π)

/-- Coordinates of a radical element in the quotient before conjugation. -/
def back (w : Lift D E) (hN : N ≤ E.N) (u : N) : w.pullback.N :=
  ⟨w.rep⁻¹ * (u : G) * w.rep, by
    apply (w.transports_pullback.radical _).mpr
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using hN u.property⟩

omit [LocallyCompactSpace G] in
theorem chart_back (w : Lift D E) (hN : N ≤ E.N) (u : N) :
    chart w (Quotient.mk _ (back w hN u)) = Quotient.mk _ (Subgroup.inclusion hN u) := by
  rw [chart_mk]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change w.rep * (w.rep⁻¹ * (u : G) * w.rep) * w.rep⁻¹ = u.val
  group

omit [LocallyCompactSpace G] in
theorem back_mul (w : Lift D E) (hN : N ≤ E.N) (u v : N) :
    back w hN (u * v) = back w hN u * back w hN v := by
  apply Subtype.ext
  change w.rep⁻¹ * ((u : G) * v.val) * w.rep =
    w.rep⁻¹ * u.val * w.rep * (w.rep⁻¹ * v.val * w.rep)
  group

variable [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace w.domain] [BorelSpace w.domain] (μ : Measure N)
  [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

/-- Compare with the original quotient measure before conjugating the flags. -/
theorem measure_of_mass (hN : N ≤ E.N) (q : N ≃ₜ w.domain)
    (hq : ∀ u, q u = Quotient.mk _ (Subgroup.inclusion hN u))
    (hinv : let _ := J.measurable
      ∀ z : w.pullback.N, MeasurePreserving (rightTranslate (D.N.subgroupOf w.pullback.N) z)
        J.ν J.ν)
    {S : Set (Plancherel.StandardIntertwining.QuotientSpace (U := D.N) w.pullback.N)}
    (hS : @MeasurableSet _ J.measurable S) (hn : J.ν S ≠ 0) (hf : J.ν S ≠ ⊤)
    (hm : μ {u : N | Quotient.mk _ (back w hN u) ∈ S} = J.ν S) :
    μ.map (fun u : N => (Quotient.mk _ (Subgroup.inclusion hN u) : w.domain)) = J.measure := by
  let := J.measurable
  let := J.borel
  let := J.positive
  let := J.finite
  let e := q.trans (chart w).symm
  have he (u : N) : e u = Quotient.mk _ (back w hN u) := by
    apply (chart w).injective
    exact ((chart w).apply_symm_apply (q u)).trans ((hq u).trans (chart_back w hN u).symm)
  have heq : μ.map e = J.ν := by
    refine map_eq_of_mass e μ J.ν ?_ hS hn hf ?_
    · intro y
      refine ⟨_, hinv (back w hN y), fun x => ?_⟩
      rw [he, he, back_mul]
      rfl
    · rw [show e ⁻¹' S = {u : N | Quotient.mk _ (back w hN u) ∈ S} by
        ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, he]]
      exact hm
  rw [← funext hq]
  change μ.map q = J.ν.map (chart w)
  rw [← heq, Measure.map_map (chart w).measurable e.measurable]
  exact congrArg (fun f : N → w.domain => μ.map f)
    (funext fun x => ((chart w).apply_symm_apply (q x)).symm)

def Radical.ofMass {L : Subgroup G} {σ : SmoothRep.{0,g,m} ℂ L} {t : π →ₗ[ℂ] σ}
    (hN : N ≤ E.N) (q : N ≃ₜ w.domain)
    (hq : ∀ u, q u = Quotient.mk _ (Subgroup.inclusion hN u))
    (hinv : let _ := J.measurable
      ∀ z : w.pullback.N, MeasurePreserving (rightTranslate (D.N.subgroupOf w.pullback.N) z)
        J.ν J.ν)
    {S : Set (Plancherel.StandardIntertwining.QuotientSpace (U := D.N) w.pullback.N)}
    (hS : @MeasurableSet _ J.measurable S) (hn : J.ν S ≠ 0) (hf : J.ν S ≠ ⊤)
    (hm : μ {u : N | Quotient.mk _ (back w hN u) ∈ S} = J.ν S)
    (φ : D.M →* L) (hc : Continuous φ)
    (ht : ∀ x v, t (π.representation x v) = σ.representation (φ x) (t v)) :
    J.Radical μ σ t :=
  ofPush hN (J.measure_of_mass μ hN q hq hinv hS hn hf hm) φ hc ht

end StandardIntegral

open private outerChart from Langlands.Endoscopy.CoTempered.RadicalCoordinatesProof

namespace Reflection
open Aubert.General
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N} (R : Reflection O)

/-- For the maximal parabolic the intersection in the Weyl quotient is trivial. -/
def maximalChart : N ≃ₜ R.maximalDomain := outerChart R

/-- Both quotients are parametrized by the original maximal radical. -/
theorem chart {U V : Subgroup G} {g : G} (hr : g = R.w)
    (h : (U = N ∧ V = N) ∨ (U = R.fine.N ∧ V = R.fine.N)) (hN : N ≤ V) :
    ∃ q : N ≃ₜ WeylQuotient U V g, ∀ u, q u = Quotient.mk _ (Subgroup.inclusion hN u) := by
  subst g
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨R.maximalChart, fun _ => rfl⟩
  · obtain ⟨e,he,_⟩ := radicalComparison.{g,g} R
    refine ⟨R.maximalChart.trans e, fun u => he u (Subgroup.inclusion hN u) ?_⟩
    change (u : G) * (u : G)⁻¹ ∈ L ⊓ R.fine.N
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _

end Reflection
end Langlands.Endoscopy.CoTempered.MainDiagram
