import Langlands.Endoscopy.Weighted.TriangularOrbit
import Langlands.GroupScheme.Lie.CocharacterGrading
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # The filtration for the orbit polynomial -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

/-- An adapted cocharacter gives the two perpendicular spaces and the
bracket images used by the invariant pairing criterion. Its rational
parabolic reaches the square dilates with all higher weight perturbations. -/
def RaoGradingStatement : Prop :=
  ∀ {F : Type t} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (X : RationalLie.Space G) (β : LinearMap.BilinForm F (RationalLie.Space G)),
    β.IsSymm → β.Nondegenerate → β.lieInvariant (RationalLie.Space G) →
    ((∃ Y, IsSl2Triple (Lie.cocharacterLieVector χ) X Y) ∨
      (X = 0 ∧ Lie.cocharacterLieVector χ = 0)) →
    let W := RationalLie.weightsFrom χ
    X ∈ weightSpace χ (Gm.powerHom _ 2) ∧
    (∀ n : ℤ, β.orthogonal (W n) = W (1 - n)) ∧
    (∀ n m : ℤ, ∀ a ∈ W n, ∀ b ∈ W m, ⁅a, b⁆ ∈ W (n + m)) ∧
    (∀ n : ℤ, -1 ≤ n → (fun a => ⁅X, a⁆) '' (W n : Set (RationalLie.Space G)) = W (n + 2)) ∧
    (∀ y ∈ W 3, ∃ u ∈ (Dynamic.unipotent χ).rationalPoints, u • X = X + y) ∧
    ∀ c : F, c ≠ 0 → ∀ y ∈ W 3,
      ∃ q ∈ (Dynamic.parabolic χ).rationalPoints, q • X = (c ^ 2) • X + y

end Langlands.Endoscopy.Weighted.Unramified
