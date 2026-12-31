import Langlands.Stabilization.Geometric.LeviCosetDescent

/-! # Rational representatives of Galois-fixed Levi cosets -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false

universe u
namespace Langlands.Stabilization.Geometric

/-- A geometric Levi coset `gL` fixed by the absolute Galois group admits
an ambient representative over the ground field. -/
def LeviGaloisCosetStatement : Prop :=
  LeviCosetDescentStatement.{u} → ∀ {k : Type u} [Field k] [CharZero k]
    {L G : GroupScheme (Spec (CommRingCat.of k))}, IsConnectedReductive G →
    ∀ m : L ⟶ G, IsLeviIn m → ∀ g : barSpec k ⟶ G.X,
      (∀ σ : Field.absoluteGaloisGroup k,
        g⁻¹ * (galArrow σ ≫ g) ∈ (SubgroupFunctor.range m).carrier (barSpec k)) →
      ∃ (r : rationalPoints G) (z : barSpec k ⟶ L.X),
        g = (toUnit (barSpec k) ≫ r) * (z ≫ m.hom.hom)

end Langlands.Stabilization.Geometric
