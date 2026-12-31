import Langlands.Stabilization.Local.WeightedReal.DerivedCharacters
import Langlands.Stabilization.Local.WeightedReal.NormCharacter
import Langlands.GroupScheme.GaloisPointRational

/-! # Smooth real multipliers compatible with norm charts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open scoped CategoryTheory.MonObj Manifold ContDiff
  Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

local notation "Ω" => AlgebraicClosure ℝ
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure ℝ)
local notation "RG" => GroupScheme (Spec (CommRingCat.of ℝ))

/-- A character trivial on the real derived group whose restriction formula
comes from a continuous, twisted-conjugacy invariant character on complex points. -/
def IsGeometricMultiplier {G : RG} [IsAffine G.X.left] (α : G ≅ G)
    (χ : rationalPoints G →* ℂˣ) : Prop :=
  (∀ z ∈ (derivedSubgroup G).carrier (Over.mk (𝟙 (Spec (CommRingCat.of ℝ)))), χ z = 1) ∧
  ∃ (e : Ω ≃ₐ[ℝ] ℂ) (u : rationalPoints ((bc).obj G) →* ℂˣ),
    (letI : TopologicalSpace Ω := TopologicalSpace.induced e inferInstance
     letI : IsAffine ((bc).obj G).X.left := by
       change IsAffine (Limits.pullback G.X.hom (toAlgebraicClosure ℝ))
       infer_instance
     letI := rationalPointTopology Ω ((bc).obj G).X
     Continuous u) ∧
    (∀ x p, u ((rationalTwist ((bc).mapIso α)).conj x p) = u p) ∧
    ∀ p, χ p = u (rationalExtend ℝ Ω G p)

/-- Smoothness, separation and transport of a family of affine multipliers
for MW V.2.1 (6)–(8), in charts with rational origins. -/
def RealNormCharacterStatement : Prop :=
  ∀ (G : RG) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (α : G ≅ G),
  (∀ (χ : rationalPoints G →* ℂˣ), IsGeometricMultiplier α χ →
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)],
      ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun p => (χ p : ℂ))) ∧
    (∀ x p, χ ((rationalTwist α).conj x p) = χ p) ∧
    ∀ p q, geometricConjugate α p q → χ p = χ q) ∧
  (∀ (D : RG) (d : D ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    GeometricallyInner α → ∀ x y,
      y ∈ leftFibre (rationalPoints.map d).range x ↔
        ∀ χ, IsGeometricMultiplier α χ → χ y = χ x) ∧
  (∀ (H : RG) [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    (θ : H ≅ H) (N : NormData α θ) (χ : rationalPoints G →* ℂˣ),
    IsGeometricMultiplier α χ →
      ∃ (ψ : rationalPoints H →* ℂˣ) (c : ℂˣ), IsGeometricMultiplier θ ψ ∧
        ∀ δ p, N.Related δ p → χ p = ψ δ * c) ∧
  ∀ (J : RG) [IsAffine J.X.left] (φ : J ≅ J) (E : Auxiliary α φ)
    (χ : rationalPoints G →* ℂˣ), IsGeometricMultiplier α χ →
      IsGeometricMultiplier φ (χ.comp E.project) ∧
      ∀ z, χ (E.project (E.includeCenter z)) = 1

#check IsGeometricMultiplier
#check RealNormCharacterStatement

end Langlands.Stabilization.Local.WeightedReal
