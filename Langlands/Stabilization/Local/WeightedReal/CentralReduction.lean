import Langlands.Stabilization.Local.WeightedReal.RealCentralTranslation
import Langlands.GroupScheme.Derived.CentralIntersectionStatement

/-! # Central reduction of a finite sum supported on derived cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {G H : GroupScheme (Spec (CommRingCat.of ℝ))}

/-- The real central subgroup inside the derived group, in central coordinates. -/
def centralDelta (d : H ⟶ G) (C : Subgroup (centralPoints G)) : Subgroup C :=
  (rationalPoints.map d).range.comap ((centralPoints G).subtype.comp C.subtype)

/-- A fibre of the projection to the quotient by left multiplication by `N`. -/
def leftFibre {X : Type} [Group X] (N : Subgroup X) (x : X) : Set X :=
  {y | ∃ n ∈ N, n * x = y}

/-- Relations killed by projection of distributions to a prescribed central character. -/
def centralRelations {X Z : Type} [AddCommGroup X] [Module ℂ X] [Group Z]
    (M : Submodule ℂ X) (L : Z → Module.End ℂ X) (χ : Z →* ℂˣ) : Submodule ℂ X :=
  Submodule.span ℂ {x | ∃ z : Z, ∃ y ∈ M, L z y - (χ z : ℂ) • y = x}

set_option maxHeartbeats 900000 in
/-- MW V.2.1, p. 497. Merge the derived cosets modulo central translation,
then average over the finite central intersection without changing the
class of the distribution modulo central character relations. -/
def CentralReductionStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (d : H ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    ∀ (C : Subgroup (centralPoints G)) (χ : C →* ℂˣ),
    Finite (centralDelta d C) ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      (α : G ≅ G) (D : SourceData α),
      let A := realArchOrbital V D h
      let N := (rationalPoints.map d).range
      ∃ L : C →* Module.End ℂ (A.Q →L[ℂ] ℂ),
        (∀ c δ f, L c δ (A.proj f) = δ (A.proj (ArchIntegrals.Central.pull V c.val f))) ∧
        ∀ M : Submodule ℂ (A.Q →L[ℂ] ℂ), (∀ c, ∀ δ ∈ M, L c δ ∈ M) →
        ∀ (s : Finset (rationalPoints G)) (δ : rationalPoints G → A.Q →L[ℂ] ℂ),
          (∀ x ∈ s, δ x ∈ M) → (∀ x ∈ s, δ x ∈ A.supported (leftFibre (X := rationalPoints G) N x)) →
          ∃ (t : Finset (rationalPoints G)) (ε : A.Q →L[ℂ] ℂ),
            ε ∈ M ∧ ε - ∑ x ∈ s, δ x ∈ centralRelations M L χ ∧
            ε ∈ A.supported (⋃ x ∈ t, leftFibre (X := rationalPoints G) N x) ∧
            (∀ x ∈ t, ∀ y ∈ t, ∀ c : C, c.val.val * x ∈ leftFibre N y → x = y) ∧
            ∀ c ∈ centralDelta d C, L c ε = (χ c : ℂ) • ε

end Langlands.Stabilization.Local.WeightedReal
