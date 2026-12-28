import Langlands.Stabilization.Local.WeightedReal.GeometricMultiplierOrder
import Langlands.Stabilization.Local.WeightedReal.CentralReduction
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary

/-! # Recovery of real distributions on individual derived cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 1000000 in
/-- MW V.2.1, p. 497, proof of (6). Each part of the distribution is a
finite linear combination of its multiples by affine characters. We use
characters normalized at the origin of the twisted chart. -/
def DerivedRecoveryStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (d : H ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      (α : G ≅ G) (D : SourceData α), GeometricallyInner α →
    let A := realArchOrbital V D h
    let N := (rationalPoints.map d).range
    ∀ (S : Set (rationalPoints G)) (s : Finset (rationalPoints G)),
      (∃ K : Set (rationalPoints G), IsCompact K ∧
        closure S ⊆ ⋃ p ∈ K, realOrbit α p) →
      S ⊆ (⋃ x ∈ s, leftFibre N x) →
      (∀ x ∈ s, ∀ y ∈ s, y ∈ leftFibre N x → y = x) →
      ∀ δ ∈ A.supported S,
      let M := Submodule.span ℂ {ε : A.Q →L[ℂ] ℂ |
        ∃ (χ : rationalPoints G →* ℂˣ)
          (hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun z => (χ z : ℂ))),
          (∀ x y, χ ((rationalTwist α).conj x y) = χ y) ∧
          ∀ f, ε (A.proj f) = δ (A.proj (smoothTestMul V hm f))}
      ∃ ε : rationalPoints G → A.Q →L[ℂ] ℂ, (∑ x ∈ s, ε x) = δ ∧
        ∀ x ∈ s, ε x ∈ A.supported (S ∩ leftFibre (X := rationalPoints G) N x) ∧ ε x ∈ M ∧
          (δ ∈ realGeom V D h → ε x ∈ realGeom V D h)

end Langlands.Stabilization.Local.WeightedReal
