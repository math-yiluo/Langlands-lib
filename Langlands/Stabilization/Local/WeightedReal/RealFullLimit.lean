import Langlands.Stabilization.Local.WeightedReal.RealUnitWeight
import Langlands.Stabilization.Local.WeightedReal.OrbitalIntegral

/-! # The two perturbation formulas for the full real Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open SimultaneousTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- MW II.1.2 and II.1.5 in the setting of V.1.3 when the Levi is the whole
group. The sums agree on the entire split component. Their common value at
zero determines every genuine limit, including at singular elements. -/
def RealFullLimitStatement : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] (θ : G ≅ G)
    (D : SourceData θ)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (R : Finset E)
    (X : RealJData (fullLeviChart D) R (centralSpace R)) (p : rationalPoints G),
    ∃ he : Equisingular (fullLeviChart D) (X.C p),
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
        (w : rationalPoints G →* ℂˣ) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
        [dg.IsHaarMeasure] [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
        let J := equisingularJ X.A volume (X.C p) he ((X.measures p).orbit dg dh) w f
        X.mwSum w p dg dh f = X.arthurSum w p dg dh f ∧
        X.mwSum w p dg dh f 0 = J ∧
        weightedJ X w p dg dh f = arthurJ X w p dg dh f ∧
        ∀ z : ℂ, Tendsto (X.mwSum w p dg dh f) (regularApproach R (centralSpace R)) (𝓝 z) →
          z = J ∧ weightedJ X w p dg dh f = J

end Langlands.Stabilization.Local.WeightedReal
