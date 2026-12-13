import Langlands.Representation.RealReductive.CentrallyFiniteFunctionConstantTermStatement
import Langlands.Representation.RealReductive.ZeroGroupAverageDetection
import Langlands.Representation.RealReductive.ZeroGroupAverageFamily

/-! # Vanishing of constant terms by compact smoothing -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Langlands.LinearLieGroup
open scoped Manifold ContDiff Langlands.RealReductive

namespace Langlands.RealReductive.ParabolicPair

open RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

/-- The order-zero spherical estimates suffice for a center-finite smooth function. -/
theorem centrallyFiniteFunctionConstantTerm : CentrallyFiniteFunctionConstantTermStatement P := by
  intro hXi hI d _ _ μN _ f hf hb H hH m Y
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let := P.nilradicalExpHomeomorph.symm.secondCountableTopology
  let : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  obtain ⟨F,I,rfl,hfin,hZ⟩ := R.exists_projectedCentralAnnihilator hI hf
  have hc : Continuous (fun g : R.zeroGroup => (F : G → ℂ) g) :=
    (show ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (F : G → ℂ) from F.2).continuous.comp
      continuous_subtype_val
  refine ⟨P.integrable_nilradicalTranslate_of_rapidXiDecay μN hXi hc hb m Y, ?_⟩
  obtain ⟨r,_,hr⟩ := P.exists_integrable_line_weight μN hXi d m
  let μ : Measure R.zeroGroup := Measure.haar
  have : μ.IsHaarMeasure := by unfold μ; infer_instance
  exact integral_eq_zero_of_zeroAverage μ hI hc hb (P.continuous_nilradicalTranslate m Y)
    (hr Y).1 (fun _ hψ => R.integral_nilradical_zeroAverage hI μ P hXi d μN F I hfin hZ hb H hH m Y hψ)

end Langlands.RealReductive.ParabolicPair
