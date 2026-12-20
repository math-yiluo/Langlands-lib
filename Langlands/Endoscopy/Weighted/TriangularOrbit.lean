import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Triangularity criterion for a rational adjoint orbit -/

noncomputable section

universe u

namespace Langlands.Endoscopy.Weighted.RationalLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

/-- The sum of all integral adjoint weight spaces of weight at least `n`. -/
def weightsFrom {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (n : ℤ) :
    Submodule k (Space G) :=
  ⨆ m : ℤ, ⨆ (_ : n ≤ m), weightSpace χ (Gm.powerHom _ m)

/-- If the positive weight differential of the orbit map covers each successive
weight quotient in `V`, all higher perturbations in `V` are reached over `k`. -/
def TriangularOrbitStatement : Prop :=
  ∀ (k : Type u) [Field k] (G H : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom] [Smooth H.X.hom]
    (j : H ⟶ G) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)
    (V : Submodule k (Space G)) (X : Space G) (d : ℤ),
    X ∈ V → X ∈ weightSpace (χ ≫ j) (Gm.powerHom _ d) →
    (∀ u : rationalPoints H, ∀ x ∈ V, rationalPoints.map j u • x ∈ V) →
    (∀ i : ℤ, 0 < i → ∀ y ∈ V ⊓ weightsFrom (χ ≫ j) (d + i),
      ∃ z ∈ weightSpace χ (Gm.powerHom _ i),
        y - ⁅Lie.targetMapLinear j k z, X⁆ ∈ weightsFrom (χ ≫ j) (d + i + 1)) →
    ∀ y ∈ V ⊓ weightsFrom (χ ≫ j) (d + 1),
      ∃ u ∈ (Dynamic.unipotent χ).rationalPoints, rationalPoints.map j u • X = X + y

end Langlands.Endoscopy.Weighted.RationalLie
