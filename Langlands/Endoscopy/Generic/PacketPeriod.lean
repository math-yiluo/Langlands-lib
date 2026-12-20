import Langlands.Endoscopy.Generic.Datum
import Langlands.Representation.RealReductive.Representation
import Langlands.Representation.Archimedean.SmoothHilbert
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Detecting generic members by truncated matrix coefficients -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Archimedean Langlands.RealReductive MeasureTheory Filter
open scoped Manifold ContDiff Topology

universe g j i h m

/-- A cutoff period of a matrix coefficient against the inverse character. -/
def cutoffPeriod {G : Type g} [Group G] [TopologicalSpace G]
    (U : Subgroup G) [MeasurableSpace U] (χ : U →* ℂˣ) (μ : Measure U)
    (R : HilbertRepresentation.{g,j} G) (ℓ₀ : R.Space →L[ℂ] ℂ) (c : U → ℂ) (v : R.Space) : ℂ :=
  ∫ u : U, c u * ((χ u)⁻¹ : ℂˣ).val * ℓ₀ (R.action u.val v) ∂μ

/-- A packet sum can detect existence even when the truncated periods have
no given limits and no member has been selected. -/
def PacketPeriodStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [TopologicalSpace F]
    {𝔤 : Type h} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    {M : Type m} [TopologicalSpace M] (I : ModelWithCorners ℝ 𝔤 M)
    {G : Type g} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
    (w : WhittakerDatum F G) [MeasurableSpace w.U] [BorelSpace w.U]
    (μ : Measure w.U) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {J : Type i} [Fintype J] (R : J → HilbertRepresentation.{g,j} G)
    (ℓ₀ : ∀ a, (R a).Space →L[ℂ] ℂ) (c : ℕ → w.U → ℂ),
    let A := fun a => cutoffPeriod w.U w.χ μ (R a) (ℓ₀ a)
    (∀ n, Continuous (c n) ∧ HasCompactSupport (c n)) →
    (∀ a, ∃ (S : Finset (List 𝔤)) (C : ℝ), ∀ v : smoothVectors I (R a).action,
      ∀ᶠ n in atTop, ‖A a (c n) v‖ ≤ C * ∑ Xs ∈ S, ‖iteratedLieDerivative I (R a).action Xs v‖) →
    (∀ a (u : w.U) (v : smoothVectors I (R a).action),
      Tendsto (fun n => A a (fun x => c n (x * u⁻¹)) v - A a (c n) v) atTop (𝓝 0)) →
    (∃ v : ∀ a, smoothVectors I (R a).action, ¬ Tendsto (fun n => ∑ a, A a (c n) (v a)) atTop (𝓝 0)) →
    ∃ a, IsGeneric I (R a).action w.U w.χ

end Langlands.Endoscopy.Generic
