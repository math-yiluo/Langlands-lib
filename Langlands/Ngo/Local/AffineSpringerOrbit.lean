import Langlands.Ngo.Local.AffineSpringerAction

/-! # Simple transitivity of the local Picard action on the regular locus -/

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- The split regular affine Springer functor is a trivialized principal
homogeneous space under the local Picard functor, uniformly in the disc. -/
def AffineSpringerOrbitStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∃ c : SpringerComparison p b χ ε,
      ∀ (kv : Type u) [Field kv] [Algebra k kv] (a : DiscParameter kv p),
      ∃ e : c.picard a ⋙ forget CommGrpCat ≅ (regularSpringer p b ε a).toFunctor,
        ∀ A : CommAlgCat.{u} (CommRingCat.of kv),
          (∀ j j' : (c.picard a).obj A, e.hom.app A (j * j') =
            ((c.regularAction a).action A).smul j (e.hom.app A j')) ∧
          Nonempty ((regularSpringer p b ε a).toFunctor.obj A) ∧
          ∀ z w : (regularSpringer p b ε a).toFunctor.obj A,
            ∃! j : (c.picard a).obj A, ((c.regularAction a).action A).smul j z = w

end Langlands.Ngo.Local
