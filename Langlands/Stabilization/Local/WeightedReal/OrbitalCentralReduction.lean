import Langlands.Stabilization.Local.WeightedReal.RealOrbitalOrder
import Langlands.Stabilization.Local.WeightedReal.CentralIntersection

/-! # Real orbital reduction and stable regular test sums -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Vanishing of the regular sums over rational classes in every geometric class,
using the given source measures and all choices of transversal. -/
def regularSumKernel {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (D : SourceData α) (h : Transfer.Archimedean.OrbitalStatement.{0}) :
    Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :=
  ⨅ p : Regular α, ⨅ T : StableRepresentatives α p,
    LinearMap.ker (∑ q ∈ T.reps, realSourceForm V D q h)

set_option maxHeartbeats 1700000 in
/-- MW V.2.1 (6), orbital reduction with the test averaging of II.1.10 (5). -/
def OrbitalCentralReductionStatement : Prop :=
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
      (C : Subgroup (centralPoints G)) (χ : C →* ℂˣ),
    let A := realArchOrbital V D h
    let N := (rationalPoints.map d).range
    let M := realOrbital V D Z h hint
    let Δ := centralDelta d C
    let K := regularSumKernel V D h
    let P := fun c : C => ArchIntegrals.Central.pull V c.val
    ∃ L : C →* Module.End ℂ (A.Q →L[ℂ] ℂ),
      (∀ c δ f, L c δ (A.proj f) = δ (A.proj (P c f))) ∧
      M ⊓ centralRelations (realGeom V D h) L χ = centralRelations M L χ ∧
      ∀ δ ∈ M, ∃ (t : Finset (rationalPoints G)) (ε : A.Q →L[ℂ] ℂ),
        let S := ⋃ x ∈ t, leftFibre (X := rationalPoints G) N x
        ε ∈ M ∧ ε - δ ∈ centralRelations M L χ ∧ DeterminedOn A S ε ∧
        (∀ x ∈ t, ∀ y ∈ t, ∀ c : C, c.val.val * x ∈ leftFibre N y → x = y) ∧
        (∀ c ∈ Δ, L c ε = (χ c : ℂ) • ε) ∧
        ((∀ c ∈ Δ, ArchIntegrals.Central.Aligned D.toMeasures c.val) →
          ∀ f ∈ K, ∃ f₀ ∈ K, (∀ c ∈ Δ, P c f₀ = (χ c : ℂ) • f₀) ∧
            ∀ g : A.tests.Test, Set.EqOn (A.value g) (A.value f₀) S →
              ε (A.proj g) = ε (A.proj f))

#check regularSumKernel
#check OrbitalCentralReductionStatement

end Langlands.Stabilization.Local.WeightedReal
