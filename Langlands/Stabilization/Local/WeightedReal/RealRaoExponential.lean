import Langlands.Endoscopy.Weighted.RaoExponential

/-! # Real exponential coordinates on positive weight spaces -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.Weighted
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- On a linear subspace of the positive weights the real exponential is a closed
embedding with polynomial matrix coefficients in every representation. -/
def RealRaoExponentialStatement
    {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of ℝ))).toGrp ⟶ G)
    {α : Type} [Fintype α] (i : (α → ℝ) →ₗ[ℝ] RationalLie.Space G) : Prop :=
  Function.Injective i → LinearMap.range i ≤ RationalLie.weightsFrom χ 1 →
  letI : TopologicalSpace (rationalPoints G) := rationalPointTopology ℝ G.X
  ∃ E : (α → ℝ) → rationalPoints G, IsClosedEmbedding E ∧
    (∀ x g, IsLieExponential G (i x) g ↔ E x = g) ∧ E 0 = 1 ∧
    (∀ x, E (-x) = (E x)⁻¹) ∧
    (∀ (q : rationalPoints G) x y, q⁻¹ • i x = i y → E y = q⁻¹ * E x * q) ∧
    (∀ x, E x ∈ RationalPoint.unipotent χ) ∧
    (LinearMap.range i = RationalLie.weightsFrom χ 1 →
      Set.range E = (RationalPoint.unipotent χ : Set (rationalPoints G))) ∧
    ∀ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)),
      (∀ x, (ρ.kernelDifferential ℝ (i x)) ^ n = 0 ∧
        ((ρ.rationalMatrix (E x) : Matrix (Fin n) (Fin n) ℝ) - 1) ^ n = 0) ∧
      ∃ p : Matrix (Fin n) (Fin n) (MvPolynomial α ℝ), ∀ x a b,
        ρ.rationalMatrix (E x) a b = MvPolynomial.eval x (p a b)

#check RealRaoExponentialStatement

end Langlands.Stabilization.Local.WeightedReal
