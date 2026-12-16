import Langlands.Ngo.ComplementaryRoots
import Langlands.Ngo.ToralQuotient

/-! # Split transfer of characteristic polynomials and its discriminant -/

noncomputable section
open AlgebraicGeometry CategoryTheory

universe u v w z
namespace Langlands.Ngo

variable (R : Type u) [CommRing R] {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
    {I : Type v} {J : Type w} (G : RootDatum I X Y) (H : RootDatum J X Y)

/-- The morphism of split Chevalley bases from the inclusion of invariant rings. -/
def toralTransfer (h : toralInvariants R G ≤ toralInvariants R H) :
    toralBase R H ⟶ toralBase R G :=
  (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (Subalgebra.inclusion h)).op

/-- The product of one linear form for each chosen complementary root. -/
def toralResultantProduct (S : Finset X) : toralAlgebra R X :=
  ∏ x ∈ S, toralLinear R x

/-- Finiteness of split transfer and factorization inside the smaller Weyl group's
invariant ring for every choice of representatives. -/
def ToralTransferStatement : Prop :=
  ∀ (R X : Type u) [CommRing R] [IsNoetherianRing R] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (Y : Type z) [AddCommGroup Y]
    (I : Type v) (J : Type w) [Finite I] [Finite J]
    (G : RootDatum I X Y) (H : RootDatum J X Y) [G.IsReduced] [Finite G.weylGroup],
    IsRootSubdatum G H →
    ∃ h : toralInvariants R G ≤ toralInvariants R H,
      (Subalgebra.inclusion h).Finite ∧ IsFinite (toralTransfer R G H h).left ∧
      toralCover R H ≫ toralTransfer R G H h = toralCover R G ∧
      ∀ S, IsComplementaryHalf G H S →
        ∃ r : toralInvariants R H, r.val = toralResultantProduct R S ∧
          Subalgebra.inclusion h (rootDiscriminant R G) =
            rootDiscriminant R H * (-1) ^ S.card * r ^ 2

end Langlands.Ngo
