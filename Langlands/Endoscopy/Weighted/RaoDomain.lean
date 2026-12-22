import Langlands.Endoscopy.Weighted.RaoCovariance
import Langlands.Endoscopy.Weighted.TriangularOrbit
import Langlands.GroupScheme.Lie.CocharacterGrading
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Sl2

/-! # The rational orbit as an open density domain -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t w z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F

/-- The inverse image of a rational parabolic orbit in linear coordinates. -/
def raoDomain {F : Type t} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (X : RationalLie.Space G) {α : Type} (i : (α → F) →ₗ[F] RationalLie.Space G) :
    Set (α → F) :=
  {x | ∃ q ∈ (Dynamic.parabolic χ).rationalPoints, q⁻¹ • X = i x}

/-- For the grading of an adapted cocharacter the orbit domain is open and
admits an expanding dilation. Any compatible twisted orbit parametrization
admits a polynomial with the matrix action of the transported parabolic. -/
def RaoDomainStatement : Prop :=
  ∀ {F : Type t} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (X : RationalLie.Space G) (β : LinearMap.BilinForm F (RationalLie.Space G)),
    β.IsSymm → β.Nondegenerate → β.lieInvariant (RationalLie.Space G) →
    (∀ q ∈ (Dynamic.parabolic χ).rationalPoints, ∀ a b, β (q • a) (q • b) = β a b) →
    ((∃ Y, IsSl2Triple (Lie.cocharacterLieVector χ) X Y) ∨
      (X = 0 ∧ Lie.cocharacterLieVector χ = 0)) →
    ∀ {α : Type} [Fintype α] (i : (α → F) →ₗ[F] RationalLie.Space G),
    Function.Injective i → LinearMap.range i = RationalLie.weightsFrom χ 2 →
    let O := raoDomain χ X i
    IsOpen O ∧ (∃ a : F, 1 < ‖a‖ ∧ Set.MapsTo (fun x => a • x) O O) ∧
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∀ {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
      [LocallyCompactSpace M] (j : rationalPoints G ≃ₜ* M) {Y : Type z}
      (C : TwistedSpace M Y) (p : Y) (ξ : (α → F) → Y),
      (∀ q ∈ (Dynamic.parabolic χ).rationalPoints, ∀ x,
        q⁻¹ • X = i x → ξ x = C.conj (j q) p) →
      let Q := (Dynamic.parabolic χ).rationalPoints.map j.toMonoidHom
      (∀ x ∈ O, ∃ g : M, C.conj g p = ξ x) ∧
      ∃ (hQ : IsClosed (Q : Set M)) (P : MvPolynomial α F),
        (∃ x ∈ O, MvPolynomial.eval x P ≠ 0) ∧
        (IsEmpty α → ∀ x, raoDensity O P x = 1) ∧ RaoLinearAction C Q hQ O P ξ

end Langlands.Endoscopy.Weighted.Unramified
