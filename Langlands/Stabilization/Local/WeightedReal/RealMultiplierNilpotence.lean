import Langlands.Stabilization.Local.WeightedReal.RealMultiplier
import Langlands.Endoscopy.GeometricTransfer.JetDual

/-! # Local nilpotence of invariant multipliers on real distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean
set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 800000 in
/-- A local version of the character argument in MW V.2.1, p. 497. On
supports with realized local dual, a multiplier vanishing on the support
acts locally nilpotently, with the exponent allowed to depend on the form. -/
def RealMultiplierNilpotenceStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (α : G ≅ G) (D : SourceData α) (m : rationalPoints G → ℂ)
    (hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ m),
    (∀ x y, m ((rationalTwist α).conj x y) = m y) →
    ∀ (S : Set (rationalPoints G)), (∀ x ∈ S, m x = 0) →
    let A := realArchOrbital V D h
    JetDual.Realized (A.Local S) →
    ∀ δ ∈ A.supported S, ∃ n : ℕ, ∀ f, δ (A.proj ((smoothTestMul V hm ^ n) f)) = 0

end Langlands.Stabilization.Local.WeightedReal
