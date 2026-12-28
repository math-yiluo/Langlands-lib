import Langlands.Stabilization.Local.WeightedReal.CentralReduction
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary

/-! # Separation of real derived cosets by smooth characters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff
  Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Characters for the separation step of MW V.2.1, p. 497, proof of (6).
The chosen chart identifies the affine characters normalized at its origin
with group characters. -/
def DerivedCharactersStatement : Prop :=
  ∀ (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (d : H ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      (α : G ≅ G), GeometricallyInner α →
    let N := (rationalPoints.map d).range
    ∃ (I : Type) (χ : I → rationalPoints G →* ℂˣ),
      (∀ i, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun x => (χ i x : ℂ))) ∧
      (∀ i x y, χ i ((rationalTwist α).conj x y) = χ i y) ∧
      (∀ x y, y ∈ leftFibre N x ↔ ∀ i, χ i y = χ i x) ∧
      ∀ x, IsClosed (leftFibre N x)

end Langlands.Stabilization.Local.WeightedReal
