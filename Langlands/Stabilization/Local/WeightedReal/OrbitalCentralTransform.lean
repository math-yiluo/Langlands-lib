import Langlands.Stabilization.Local.WeightedReal.RealOrbitalOrder
import Mathlib.MeasureTheory.Group.Integral

/-! # Central integration of real orbital forms on compact tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Compactness over compact subsets of the chart, modulo the derived group. -/
def CompactCentralTransport {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (N : Subgroup (rationalPoints G)) (C : Subgroup (centralPoints G)) : Prop :=
  ∀ K : Set (rationalPoints G), IsCompact K → IsCompact {c : C | ∃ n ∈ N, c.val.val * n ∈ K}

/-- Integrand for projection on the central character, using pullback by left multiplication. -/
def centralCoefficient {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    {C : Subgroup (centralPoints G)} (χ : C →* ℂˣ)
    (F : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) →ₗ[ℂ] ℂ)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) (c : C) : ℂ :=
  (χ c : ℂ)⁻¹ * F (ArchIntegrals.Central.pull V c.val f)

set_option maxHeartbeats 1500000 in
/-- Central projection on compact tests for the orbital case of MW V.2.1 (6). -/
def OrbitalCentralTransformStatement : Prop :=
  ∀ (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (d : H ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      (α : G ≅ G), GeometricallyInner α →
    ∀ (D : SourceData α) (Z : ∀ p, RealCentralizer α p) (hint : RealOrbitalIntegrable V D Z)
      (C : Subgroup (centralPoints G)) (χ : C →* ℂˣ), Continuous (fun c => (χ c : ℂ)) →
      CompactCentralTransport (rationalPoints.map d).range C →
    ∀ [MeasurableSpace C] [BorelSpace C] (ν : Measure C)
      [IsFiniteMeasureOnCompacts ν] [Measure.IsMulRightInvariant ν],
    let O := orbitalSpan (realOrbitForm V D Z hint)
    let T := ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)
    (∀ F ∈ O, ∀ f : T, Continuous (centralCoefficient V χ F f) ∧
      HasCompactSupport (centralCoefficient V χ F f) ∧ Integrable (centralCoefficient V χ F f) ν) ∧
    ∃ P : O →ₗ[ℂ] T →ₗ[ℂ] ℂ,
      (∀ F f, P F f = ∫ c, centralCoefficient V χ F.val f c ∂ν) ∧
      ∀ (z : C) (F E : O), (∀ f, E.val f = F.val (ArchIntegrals.Central.pull V z.val f)) →
        P E = (χ z : ℂ) • P F

#check CompactCentralTransport
#check centralCoefficient
#check OrbitalCentralTransformStatement

end Langlands.Stabilization.Local.WeightedReal
