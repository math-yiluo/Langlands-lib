import Langlands.Stabilization.Local.WeightedReal.FullLeviKernel
import Langlands.TraceFormula.Local.ConstantTerm.Basic

/-! # The full Levi Haar measure and the Iwasawa factors of the kernel -/

noncomputable section

open MeasureTheory Langlands.RealReductive Langlands.TraceFormula.Local.ConstantTerm
open scoped NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Multiplying the Levi slice by the split center gives the full Levi
Haar measure. With this choice the two kernel factors multiply to the
scalar of the Iwasawa measure on the radical and compact subgroup. -/
def LeviHaarStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R), R.IsInnerType →
    ∃ e : (P.leviSlice × R.splitComponent) ≃ₜ* P.leviSubgroup,
      (∀ l a, (e (l, a) : G) = ((l : R.zeroGroup) : G) * a) ∧
      ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
        [MeasurableSpace R.splitComponent] [BorelSpace R.splitComponent]
        [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
        (μL : Measure P.leviSlice) (μZ : Measure R.splitComponent) (μN : Measure P.nilradicalSubgroup)
        [μL.IsHaarMeasure] [μZ.IsHaarMeasure] [μN.IsHaarMeasure],
        let dm := (μL.prod μZ).map e
        dm.IsHaarMeasure ∧
        ∀ (μ : Measure R.zeroGroup) (dg : Measure G) [dg.IsHaarMeasure]
          (c r : ℝ≥0), 0 < c → 0 < r →
          μ = c • Measure.map P.inducingSliceCompactMul ((μL.prod μN).prod R.maximalCompactHaar) →
          dg = r • splitProductMeasure μ μZ →
          ∀ (I : IwasawaChart G P.leviSubgroup), (∀ z, I.i z = (z : G)) →
          ∀ (n : P.nilradicalSubgroup ≃ₜ* I.U) (k : R.maximalCompact ≃ₜ* I.K),
          (∀ x, (n x : G) = x) → (∀ x, (k x : G) = x) →
          let ν := (r * c) • ((μN.map n).prod (R.maximalCompactHaar.map k))
          I.IsIwasawaMeasure dg dm ν ∧ I.radicalMeasure dg dm = ν

end Langlands.Stabilization.Local.WeightedReal
