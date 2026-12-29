import Langlands.Stabilization.Local.WeightedReal.OrbitalCentralReduction
import Langlands.Stabilization.Local.WeightedReal.OrbitalCentralTransform

/-! # Kernel and stable image of the central projection on real orbital forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 2300000 in
/-- MW II.1.10 (4)–(5) and V.2.1 (6), on compact test pairings of orbital forms. -/
def OrbitalStableProjectionStatement : Prop :=
  ∀ (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    (d : H ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    (∀ (τ : H ≅ H) (c : Polynomial ℝ), RealAdjointFiberStatement τ c) →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      (α : G ≅ G), GeometricallyInner α →
    ∀ (h : Transfer.Archimedean.OrbitalStatement.{0}) (D : SourceData α)
      (Z : ∀ p, RealCentralizer α p) (hint : RealOrbitalIntegrable V D Z)
      (C : Subgroup (centralPoints G)) (χ : C →* ℂˣ), Continuous (fun c => (χ c : ℂ)) →
    CompactCentralTransport (rationalPoints.map d).range C →
    ∀ [LocallyCompactSpace C] [MeasurableSpace C] [BorelSpace C] (ν : Measure C)
      [IsFiniteMeasureOnCompacts ν] [Measure.IsMulRightInvariant ν] [Measure.IsOpenPosMeasure ν],
    let A := realArchOrbital V D h
    let M := realOrbital V D Z h hint
    let K := regularSumKernel V D h
    let P := fun (δ : A.Q →L[ℂ] ℂ) (f : A.tests.Test) =>
      ∫ c, centralCoefficient V χ (orbitalPull A δ) f c ∂ν
    ∃ L : C →* Module.End ℂ (A.Q →L[ℂ] ℂ),
      (∀ c δ f, L c δ (A.proj f) = δ (A.proj (ArchIntegrals.Central.pull V c.val f))) ∧
      ∀ δ ∈ M,
        ((∀ f, P δ f = 0) ↔ δ ∈ centralRelations M L χ) ∧
        ((∀ f ∈ K, P δ f = 0) →
          ∃ ε ∈ M, ε - δ ∈ centralRelations M L χ ∧ ∀ f ∈ K, ε (A.proj f) = 0) ∧
        ((∀ c : C, ArchIntegrals.Central.Aligned D.toMeasures c.val) →
          (∃ ε ∈ M, ε - δ ∈ centralRelations M L χ ∧ ∀ f ∈ K, ε (A.proj f) = 0) →
            ∀ f ∈ K, P δ f = 0)

#check OrbitalStableProjectionStatement

end Langlands.Stabilization.Local.WeightedReal
