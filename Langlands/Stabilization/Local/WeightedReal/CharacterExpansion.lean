import Langlands.Stabilization.Local.WeightedReal.CharacterStableProjection

/-! # Finite character expansions of real distributions -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Finite expansion of the pairing with character multiples, with the same
finite set of evaluation points for all compact smooth tests. -/
def ExpandsOn {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] (α : G ≅ G) (N : Subgroup (rationalPoints G))
    (F : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) →ₗ[ℂ] ℂ)
    (s : Finset (rationalPoints G)) : Prop :=
  ∀ f, ∃ a : rationalPoints G → ℂ, ∀ (τ : rationalPoints G →* ℂˣ)
    (hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun y => (τ y : ℂ))),
    (∀ y z, τ ((rationalTwist α).conj y z) = τ z) →
    (∀ y z, z ∈ leftFibre N y → τ z = τ y) →
    F (smoothTestMul V hm f) = ∑ x ∈ s, (τ x : ℂ) * a x

/-- The annihilator of the regular stable sum kernel in the invariant dual. -/
def regularStableDual {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (D : SourceData α) (h : Transfer.Archimedean.OrbitalStatement.{0}) :
    Submodule ℂ ((realArchOrbital V D h).Q →L[ℂ] ℂ) where
  carrier := {δ | ∀ f ∈ regularSumKernel V D h, δ ((realArchOrbital V D h).proj f) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro δ ε hδ hε f hf
    exact (congrArg₂ (· + ·) (hδ f hf) (hε f hf)).trans (add_zero _)
  smul_mem' := by
    intro c δ hδ f hf
    exact (congrArg (c • ·) (hδ f hf)).trans (smul_zero _)

set_option maxHeartbeats 2100000 in
/-- A pairing criterion for the character splitting used in MW V.2.1 (6),
its inheritance by the stable part and its orbital base case. -/
def CharacterExpansionStatement : Prop :=
  ∀ (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (d : H ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      (α : G ≅ G), GeometricallyInner α →
    ∀ (h : Transfer.Archimedean.OrbitalStatement.{0}) (D : SourceData α),
    let A := realArchOrbital V D h
    let N := (rationalPoints.map d).range
    let split := fun M : Submodule ℂ (A.Q →L[ℂ] ℂ) => M ≤ ⨆ x, M ⊓ characterFibre V D h N x
    (∀ M : Submodule ℂ (A.Q →L[ℂ] ℂ),
      (split M ↔ (∀ δ ∈ M, ∃ s, ExpandsOn V α N (orbitalPull A δ) s) ∧
        ∀ (τ : rationalPoints G →* ℂˣ)
          (hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun y => (τ y : ℂ))),
          (∀ y z, τ ((rationalTwist α).conj y z) = τ z) →
          (∀ y z, z ∈ leftFibre N y → τ z = τ y) →
          ∀ δ ∈ M, ∃ ε ∈ M, ∀ f, ε (A.proj f) = δ (A.proj (smoothTestMul V hm f))) ∧
      (split M → split (M ⊓ regularStableDual V D h))) ∧
    ∀ (C : ∀ p, RealCentralizer α p) (hint : RealOrbitalIntegrable V D C),
      split (realOrbital V D C h hint)

#check ExpandsOn
#check regularStableDual
#check CharacterExpansionStatement

end Langlands.Stabilization.Local.WeightedReal
