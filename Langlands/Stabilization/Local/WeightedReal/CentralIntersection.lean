import Langlands.Stabilization.Local.WeightedReal.DerivedSplitting

/-! # Intersections under projection to real central coinvariants -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Intersection of two images in the algebraic quotient by `R`. -/
def ImageIntersection {E : Type} [AddCommGroup E] [Module ℂ E]
    (R M B : Submodule ℂ E) : Prop :=
  (M ⊓ B).map R.mkQ = M.map R.mkQ ⊓ B.map R.mkQ

set_option maxHeartbeats 1500000 in
/-- The algebraic intersection and reduction argument for MW V.2.1 (6).
Here `χ` is the eigencharacter for the transpose of `f(x) ↦ f(cx)`. -/
def CentralIntersectionStatement : Prop :=
  ∀ (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    (d : H ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    (∀ (τ : H ≅ H) (c : Polynomial ℝ), RealAdjointFiberStatement τ c) →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      (α : G ≅ G), GeometricallyInner α →
    ∀ (h : Transfer.Archimedean.OrbitalStatement.{0}) (D : SourceData α)
      (C : Subgroup (centralPoints G)) (χ : C →* ℂˣ),
    let A := realArchOrbital V D h
    let N := (rationalPoints.map d).range
    ∃ L : C →* Module.End ℂ (A.Q →L[ℂ] ℂ),
      (∀ c δ f, L c δ (A.proj f) = δ (A.proj (ArchIntegrals.Central.pull V c.val f))) ∧
      let W := realGeom V D h
      let R := centralRelations W L χ
      let ok := fun M : Submodule ℂ (A.Q →L[ℂ] ℂ) =>
        M ≤ W ∧ ClosedUnderAffineCharacters V D h M ∧ ∀ c, ∀ δ ∈ M, L c δ ∈ M
      ∀ M, ok M →
        M ⊓ R = centralRelations M L χ ∧
        (∀ B, ok B → ImageIntersection R M B) ∧
        ∀ δ ∈ M, ∃ (t : Finset (rationalPoints G)) (ε : A.Q →L[ℂ] ℂ),
          ε ∈ M ∧ ε - δ ∈ centralRelations M L χ ∧
          ε ∈ A.supported (⋃ x ∈ t, leftFibre (X := rationalPoints G) N x) ∧
          (∀ x ∈ t, ∀ y ∈ t, ∀ c : C, c.val.val * x ∈ leftFibre N y → x = y) ∧
          ∀ c ∈ centralDelta d C, L c ε = (χ c : ℂ) • ε

#check ImageIntersection
#check CentralIntersectionStatement

end Langlands.Stabilization.Local.WeightedReal
