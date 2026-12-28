import Langlands.Stabilization.Local.WeightedReal.RealMultiplier

/-! # Vanishing order on real supports with compact orbit representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean
set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 800000 in
/-- The generalized weight property used in MW V.2.1, p. 497, proof of (6).
Compact support of the orbit representatives gives a uniform exponent for all tests. -/
def GeometricMultiplierOrderStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (α : G ≅ G) (D : SourceData α) (m : rationalPoints G → ℂ)
    (hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ m),
    (∀ x y, m ((rationalTwist α).conj x y) = m y) →
    ∀ (S : Set (rationalPoints G)), (∀ x ∈ S, m x = 0) →
    (∃ K : Set (rationalPoints G), IsCompact K ∧
      closure S ⊆ ⋃ p ∈ K, realOrbit α p) →
    let A := realArchOrbital V D h
    ∀ δ ∈ A.supported S, ∃ n : ℕ, ∀ k ≥ n, ∀ f,
      δ (A.proj ((smoothTestMul V hm ^ k) f)) = 0

end Langlands.Stabilization.Local.WeightedReal
