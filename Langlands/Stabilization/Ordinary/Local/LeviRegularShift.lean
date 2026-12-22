import Langlands.Stabilization.Geometric.OrbitalClasses

/-! # Strong regularity after a central translation in a Levi subgroup -/

open CategoryTheory AlgebraicGeometry Filter Langlands.GroupScheme
open Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

/-- A cocharacter defining a Levi factors through its centre. Translation by
that factor preserves strong regularity in the Levi and gives ambient strong
regularity outside a finite set of parameters depending on the point. -/
def LeviRegularShiftStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (M G : Component k) (j : M.G ⟶ G.G)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G.G),
    (Dynamic.centralizer χ).IsRepresentedBy j →
    ∃ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M.G, ψ ≫ j = χ ∧ IsCentral ψ ∧
      ∀ x : M.points, M.StronglyRegular x →
        (∀ t, M.StronglyRegular (rationalPoints.map ψ t * x)) ∧
        ∀ᶠ t in cofinite, G.StronglyRegular (rationalPoints.map j (rationalPoints.map ψ t * x))

end Langlands.Stabilization.Ordinary.Local
