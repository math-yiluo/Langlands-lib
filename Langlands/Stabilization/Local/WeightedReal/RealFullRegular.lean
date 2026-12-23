import Langlands.Stabilization.Local.WeightedReal.RealFullLimit

/-! # Convergence of the two full-Levi formulas at real strongly regular points -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open SimultaneousTransfer Transfer.Archimedean GeometricTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The full Levi with the neutral Haar normalization of the regular orbital
integral. The two perturbation sums converge to that integral, independently
of the centralizer model in the perturbation coordinates. -/
def RealFullRegularStatement : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] (θ : G ≅ G)
    (D : SourceData θ) (N : ArchIntegrals.Neutral D) (p : Regular θ)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (R : Finset E)
    (X : RealJData (fullLeviChart D) R (centralSpace R)),
    ∃ h : (fullLeviChart D).stabilizer (X.C p.val) = neutralPoints (N.model p).i,
      let m : OrbitMeasure D.dg ((fullLeviChart D).stabilizer (X.C p.val)) :=
        h.symm ▸ N.measure p
      ∃ (dh : Measure (X.neutral p.val)) (hdh : dh.IsHaarMeasure),
        letI := hdh
        dh.map (X.measures p.val).e = m.dh ∧
        ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
          [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
          (k : ArchIntegrals.SourceConverges D V)
          (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
          let I := ArchIntegrals.source D N V k p f
          let l := regularApproach R (centralSpace R)
          Tendsto (X.mwSum D.ω p.val D.dg dh f) l (𝓝 I) ∧
          Tendsto (X.arthurSum D.ω p.val D.dg dh f) l (𝓝 I) ∧
          weightedJ X D.ω p.val D.dg dh f = I ∧ arthurJ X D.ω p.val D.dg dh f = I

end Langlands.Stabilization.Local.WeightedReal
