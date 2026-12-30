import Langlands.Ngo.LieRegularSemisimple
import Langlands.Ngo.PrincipalBorel
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.ValuationRing

/-! # A factorization of conjugators over a separably closed valued field -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Local

/-- Two points in the same regular semisimple fibre are conjugate by an
integral point times a point of the positive Borel subgroup. -/
def DiscBorelConjugacyStatement : Prop :=
  ∀ {k R E : Type u} [Field k] [CommRing R] [IsDomain R] [ValuationRing R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    [Field E] [IsSepClosed E] [Algebra k R] [Algebra k E] [Algebra R E]
    [IsScalarTower k R E] [IsFractionRing R E]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum},
    GoodCharacteristic k p.base → Lie.RepresentsAdjoint G b → IsCharacteristicMap p χ →
    ∀ (c : toralInvariants k p.rootDatum →ₐ[k] E), IsUnit (c (rootDiscriminant k p.rootDatum)) →
      ∀ x y : Additive (lieKernel G E),
        Lie.vectorPoints G E x ≫ χ = toralBasePoints k p.rootDatum E c →
        Lie.vectorPoints G E y ≫ χ = toralBasePoints k p.rootDatum E c →
        ∃ (g : Lie.AffinePoints G R) (v : Lie.AffinePoints G E),
          v ∈ (Dynamic.parabolic p.positiveGm).carrier _ ∧
          adjoint G E (Lie.affineMap G (IsScalarTower.toAlgHom k R E) g * v) x = y

end Langlands.Ngo.Local
