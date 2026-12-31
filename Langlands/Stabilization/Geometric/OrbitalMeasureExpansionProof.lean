import Langlands.Stabilization.Geometric.OrbitalMeasureExpansion
import Langlands.Stabilization.Geometric.ConjugacyMeasureProof

/-! # Decomposition by restriction to the individual classes -/

noncomputable section

open MeasureTheory Langlands.TraceFormula Langlands.QuotientIntegration
open scoped ENNReal NNReal

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Geometric

/-- Restrict to each class before passing to arbitrary integrable tests. -/
theorem orbitalMeasureExpansion : OrbitalMeasureExpansionStatement.{u,v,w} := by
  intro G _ _ _ _ _ _ _ _ μ _ hi B _ x hx m expands
  let C := fun i => {y | IsConj (x i) y}
  have hC : ∀ i, MeasurableSet (C i) := fun i => (conjugacyMeasure (x i) μ hi).2.1
  have hd : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ ha hb => hij (hx i j (IsConj.trans ha (IsConj.symm hb)))
  have hmain : (∀ᵐ y ∂μ, ∃ i, IsConj (x i) y) → ∃ c, expands c := by
    intro h
    have he : μ = ∑ i, μ.restrict (C i) := by
      have hc : ∀ᵐ y ∂μ, y ∈ ⋃ i, C i := by
        filter_upwards [h] with y hy using Set.mem_iUnion.mpr hy
      rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hd hC,
        Measure.restrict_eq_self_of_ae_mem hc]
    have hw (i : B) : ∃ c : ℝ≥0, μ.restrict (C i) = (c : ℝ≥0∞) • (m i).image ∧
        (c ≠ 0 ↔ μ (C i) ≠ 0) :=
      ((conjugacyMeasure (x i) μ hi).2.2 (m i)).2
    choose c hc hne using hw
    have heq : μ = ∑ i, (c i : ℝ≥0∞) • (m i).image := he.trans (Finset.sum_congr rfl fun i _ => hc i)
    refine ⟨c, heq, hne, fun f hf => ?_⟩
    have htest (i : B) : Integrable f (μ.restrict (C i)) ∧
        (∫ y, f y ∂μ.restrict (C i)) = ((c i : ℝ) : ℂ) * (m i).eval f := by
      let := borel (LeftQuotient (twistedCentralizer (MonoidHom.id G) (x i)))
      have hp := ((conjugacyMeasure (x i) μ hi).2.2 (m i)).1
      let p := twistedOrbitFunction (MonoidHom.id G) (x i) id
      have hcomp : f ∘ p = twistedOrbitFunction (MonoidHom.id G) (x i) f := by
        funext q
        exact Quotient.inductionOn q fun _ => rfl
      rw [hc i, OrbitalLift.QuotientMeasure.image]
      constructor
      · refine Integrable.smul_measure (hp.integrable_map_iff.mpr ?_) (ENNReal.coe_ne_top)
        rw [hcomp]
        exact hf i
      · rw [integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, hp.integral_map]
        change _ * (∫ q, (f ∘ p) q ∂(m i).ν) = _
        rw [hcomp]
        rfl
    have hint : ∀ i ∈ Finset.univ, Integrable f (μ.restrict (C i)) := fun i _ => (htest i).1
    rw [he, integral_finsetSum_measure hint]
    exact ⟨integrable_finsetSum_measure.mpr hint, Finset.sum_congr rfl fun i _ => (htest i).2⟩
  refine ⟨hmain, ?_⟩
  intro U _ a D hD ha hopen
  have hcov : ∀ᵐ y ∂μ, ∃ i, IsConj (x i) y := by
    filter_upwards [hopen] with y hy
    obtain ⟨z, hz, hz'⟩ := hD.inter_open_nonempty _ isOpen_interior hy
    obtain ⟨i, hi'⟩ := ha z hz'
    have hzy : z ∈ {w | IsConj y (a w)} := interior_subset hz
    exact ⟨i, hi'.trans (IsConj.symm hzy)⟩
  obtain ⟨c, hc⟩ := hmain hcov
  refine ⟨c, hc, fun i hci => ?_⟩
  have hm : μ (C i) ≠ 0 := (hc.2.1 i).mp hci
  have : (ae (μ.restrict (C i))).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hm)
  obtain ⟨y, hy, h⟩ := ((ae_restrict_mem (μ := μ) (hC i)).and (ae_restrict_of_ae hopen)).exists
  exact h.mono (interior_mono fun z hz => IsConj.trans hy hz)

end Langlands.Stabilization.Geometric
