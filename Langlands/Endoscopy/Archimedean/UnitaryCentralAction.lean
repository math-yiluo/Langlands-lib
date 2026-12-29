import Langlands.Representation.RealReductive.GeneralizedTraceCharacter
import Langlands.Representation.RealReductive.HarishChandraManifoldEnvelopingAction
import Langlands.Representation.Archimedean.HarishChandraIntegratedEnvelopingAction

/-! # Unitary generalized blocks and central derivatives of tests -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe d u w

/-- Left regular action of the enveloping center in the exponential chart. -/
def centralTest {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    (z : R.envelopingCenter) : Module.End ℂ (GlobalTestFunction R) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let := R.lieGroup (minSmoothness ℝ 3)
  exact leftRegularTestEnvelopingAction 𝓘(ℝ, R.lieAlgebra) (G := G) (R.expChartEnvelopingEquiv z.val)

/-- On an admissible unitary representation with generalized infinitesimal
character, the center acts by the given scalars on all smooth vectors and on
all integrated tests. -/
def UnitaryCentralActionStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    (V : HilbertRepresentation.{u,w} G), V.IsUnitary →
    IsAdmissibleLC V.action R.maximalCompact →
    ∀ χ, HasGeneralizedInfinitesimalCharacter R V χ →
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := moduleNormedRing_completeSpace 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI := R.lieGroup (minSmoothness ℝ 3)
    let I := 𝓘(ℝ, R.lieAlgebra)
    ∀ z : R.envelopingCenter,
      (∀ x : Langlands.Archimedean.smoothVectors I V.action,
        SmoothVectorManifold.envelopingAction I V.action (R.expChartEnvelopingEquiv z.val) x =
          χ z • x) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
        (f : GlobalTestFunction R) (x : V.Space),
        (∫ g, (centralTest R z f).val g • V.action g x ∂μ) =
          χ z • ∫ g, f.val g • V.action g x ∂μ

end Langlands.Endoscopy.Archimedean
