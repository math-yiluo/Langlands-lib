import Langlands.Stabilization.Local.Weighted.CoverTestsStatement
import Langlands.TraceFormula.Local.EquisingularJ

/-! # Transport of chamber heights and Arthur's weights under a central covering -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer TraceFormula.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe w

namespace CentralCoverChart

/-- Compatibility of the Iwasawa factors for the map `x ↦ q(x)i(u)` and of
Haar measures on the relative real spaces. The parabolics may be reindexed. -/
structure IwasawaMatch {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G S : SourceSpace F}
    {M N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
    {τ : M ≅ M} {σ : N ≅ N} {I J : Type w} [Finite I] [Finite J]
    {V W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (C : CentralCoverChart G S) (A : ParabolicHeights G.α τ I V)
    (B : ParabolicHeights S.α σ J W) (dV : Measure V) (dW : Measure W)
    (u : rationalPoints M) (r : I ≃ J) (e : W ≃ₗ[ℝ] V) : Prop where
  measure : dV = dW.map e
  levi : ∀ m, ∃ y, C.proj ((B.parabolic B.base).chart.i m) = (A.parabolic A.base).chart.i y ∧
    A.project (localHeight M y).toAdd = e (B.project (localHeight N m).toAdd)
  radical : ∀ i (n : (B.parabolic (r i)).chart.U),
    ((A.parabolic A.base).chart.i u)⁻¹ * C.proj n.val * (A.parabolic A.base).chart.i u ∈
      (A.parabolic i).chart.U
  compact : ∀ k : (B.parabolic B.base).chart.K,
    ((A.parabolic A.base).chart.i u)⁻¹ * C.proj k.val * (A.parabolic A.base).chart.i u ∈
      (A.parabolic A.base).chart.K

end CentralCoverChart

/-- MW III.3.3, the translation of all chamber heights by the same vector
and the resulting equality of the two weights. -/
def CoverHeightsLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G S : SourceSpace F}
    {M N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
    {τ : M ≅ M} {σ : N ≅ N} {I J : Type w} [Finite I] [Finite J]
    {V W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (C : CentralCoverChart G S) (A : ParabolicHeights G.α τ I V)
    (B : ParabolicHeights S.α σ J W) (dV : Measure V) [dV.IsAddHaarMeasure]
    (dW : Measure W) [dW.IsAddHaarMeasure] (u : rationalPoints M) (r : I ≃ J) (e : W ≃ₗ[ℝ] V),
    C.IwasawaMatch A B dV dW u r e → ∀ x,
    let g := C.proj x * (A.parabolic A.base).chart.i u
    (∀ i, A.height i g = A.project (localHeight M u).toAdd + e (B.height (r i) x)) ∧
    arthurWeight dV (fun i => -A.height i g) = arthurWeight dW (fun j => -B.height j x)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.IwasawaMatch
#check Langlands.Stabilization.Local.Weighted.CoverHeightsLaws
end Langlands.Stabilization.Local.Weighted
