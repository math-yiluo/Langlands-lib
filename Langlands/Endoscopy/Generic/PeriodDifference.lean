import Langlands.Endoscopy.Generic.PacketPeriod
import Langlands.Representation.Archimedean.SmoothDerivativeTopology
import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # Finite differences of Whittaker periods -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Archimedean Langlands.RealReductive MeasureTheory Filter
open scoped Manifold ContDiff Topology

universe g j i h m

/-- A single left difference regularizes the coefficient. Only the witnesses
for nonvanishing need to have small left cutoff error. -/
def PeriodDifferenceStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [TopologicalSpace F]
    {𝔤 : Type h} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    {M : Type m} [TopologicalSpace M] (I : ModelWithCorners ℝ 𝔤 M)
    {G : Type g} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
    (w : WhittakerDatum F G) [MeasurableSpace w.U] [BorelSpace w.U]
    (μ : Measure w.U) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {J : Type i} [Fintype J] (R : J → HilbertRepresentation.{g,j} G)
    [∀ a, BarrelledSpace ℂ (DerivativeSmoothVectors I (R a).action)]
    (L : ∀ a, (R a).Space →L[ℂ] ℂ) (c : ℕ → w.U → ℂ) (u : w.U) (b : ℂ),
    let f := fun a (x : w.U) (v : smoothVectors I (R a).action) => L a ((R a).action x.val v.val)
    (w.χ u : ℂ) ≠ b →
    (∀ n, Continuous (c n) ∧ HasCompactSupport (c n)) →
    (∀ n x, ‖c n x‖ ≤ 1) → (∀ x, Tendsto (fun n => c n x) atTop (𝓝 1)) →
    (∀ a v, Integrable (fun x => f a (u * x) v - b * f a x v) μ) →
    (∃ v : ∀ a, smoothVectors I (R a).action,
      (∀ a, Tendsto (fun n => ∫ x, ‖c n (u⁻¹ * x) - c n x‖ * ‖f a x (v a)‖ ∂μ) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun n => ∑ a, cutoffPeriod w.U w.χ μ (R a) (L a) (c n) (v a)) atTop (𝓝 0)) →
    ∃ a, IsGeneric I (R a).action w.U w.χ

end Langlands.Endoscopy.Generic
