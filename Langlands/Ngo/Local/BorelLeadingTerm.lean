import Langlands.Ngo.RootElimination

/-! # A centralizer bound from simple coordinates in the Borel Lie algebra -/

universe u

open AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.Local

/-- A toral vector in standard position plus the corresponding partial pinned
sum has Lie centralizer of dimension at most the rank even after adding
arbitrary terms of height at least two. -/
def BorelLeadingTermStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ (ξ : lieKernel p.torus.toGrp k) (l : characterLattice p.torus →+ ℚ),
    (∀ i ∈ p.base.support, 0 ≤ l (p.rootDatum.root i)) →
    (∀ i, (Lie.characterValue (p.rootDatum.root i) ξ.val : DualNumber k).snd = 0 ↔
      l (p.rootDatum.root i) = 0) →
    ∀ S : Finset p.base.support, (∀ i : p.base.support, i ∈ S ↔ l (p.rootDatum.root i) = 0) →
    ∀ y : Additive (lieKernel G k), y ∈ (⨆ i : ℤ, ⨆ _ : 2 ≤ i, principalGrade p i) →
      Module.finrank k (LinearMap.ker (LieAlgebra.ad k _
        (toralVector p ξ + partialPrincipalPlus p S + y))) ≤
        Module.finrank ℤ (characterLattice p.torus)

end Langlands.Ngo.Local
