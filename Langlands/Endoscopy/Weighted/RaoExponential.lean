import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.Endoscopy.Weighted.TriangularOrbit
import Langlands.GroupScheme.Rational.PointDecomposition

/-! # Exponential coordinates on positive weight spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

/-- On any linear subspace of the positive weights the exponential has a
closed image in the group. It fills the rational unipotent radical on the
whole positive part and has polynomial matrix entries in every representation. -/
def RaoExponentialStatement : Prop :=
  ∀ {F : Type t} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    {α : Type} [Fintype α] (i : (α → F) →ₗ[F] RationalLie.Space G),
    Function.Injective i → LinearMap.range i ≤ RationalLie.weightsFrom χ 1 →
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∃ E : (α → F) → rationalPoints G, IsClosedEmbedding E ∧
      (∀ x g, IsLieExponential G (i x) g ↔ E x = g) ∧ E 0 = 1 ∧
      (∀ x, E (-x) = (E x)⁻¹) ∧
      (∀ (q : rationalPoints G) x y, q⁻¹ • i x = i y → E y = q⁻¹ * E x * q) ∧
      (∀ x, E x ∈ RationalPoint.unipotent χ) ∧
      (LinearMap.range i = RationalLie.weightsFrom χ 1 →
        Set.range E = (RationalPoint.unipotent χ : Set (rationalPoints G))) ∧
      ∀ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)),
        (∀ x, (ρ.kernelDifferential F (i x)) ^ n = 0 ∧
          ((ρ.rationalMatrix (E x) : Matrix (Fin n) (Fin n) F) - 1) ^ n = 0) ∧
        ∃ p : Matrix (Fin n) (Fin n) (MvPolynomial α F), ∀ x a b,
          ρ.rationalMatrix (E x) a b = MvPolynomial.eval x (p a b)

end Langlands.Endoscopy.Weighted.Unramified
