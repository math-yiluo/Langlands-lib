import Langlands.Stabilization.Geometric.MultipleHom

/-! # Descent of a coset of a rational Levi -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false

universe u
namespace Langlands.Stabilization.Geometric

/-- A coset of a rational Levi over a cover, agreeing after pullback
along each pair of maps to the cover, has a rational representative. -/
def LeviCosetDescentStatement : Prop :=
  ∀ {k : Type u} [Field k] {L G : GroupScheme (Spec (CommRingCat.of k))},
    IsConnectedReductive G → ∀ m : L ⟶ G, IsLeviIn m →
    ∀ {U : Over (Spec (CommRingCat.of k))} (e : U ⟶ 𝟙_ (Over (Spec (CommRingCat.of k))))
      [EffectiveEpi e.left] (g : U ⟶ G.X),
      (∀ {T : Over (Spec (CommRingCat.of k))} (a b : T ⟶ U),
        (a ≫ g)⁻¹ * (b ≫ g) ∈ (SubgroupFunctor.range m).carrier T) →
      ∃ (r : rationalPoints G) (z : U ⟶ L.X), g = (e ≫ r) * (z ≫ m.hom.hom)

end Langlands.Stabilization.Geometric
