import Langlands.Endoscopy.LieGlobal.StableTransport
import Langlands.Endoscopy.LieGlobal.LieOrbital
import Langlands.Global.AdelicGroupNormOneFunctorial

/-! # Transport of norm-one adelic Lie stabilizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme

universe u

/-- The isomorphism of the full commutative centralizers obtained from
stable conjugacy induces a topological group isomorphism on the stabilizers
in the ambient norm-one group and identifies their principal subgroups. -/
def AdelicTransportStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    (K : Type u) [Field K] [Algebra k K] [IsGalois k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {T U : CommGroupScheme (Spec (CommRingCat.of k))}
    (X Y : Additive (lieKernel G k)) (i : T.toGrp ⟶ G) (j : U.toGrp ⟶ G),
    IsClosedSubgroup i → IsClosedSubgroup j →
    (Lie.elementCentralizer G X.toMul).IsRepresentedBy i →
    (Lie.elementCentralizer G Y.toMul).IsRepresentedBy j →
    Y ∈ LieKernel.stable G K X →
    ∃ e : T.toGrp ≅ U.toGrp, TransportsLie K X Y i j e ∧
      ∃ E : adelicLieStabilizer X ≃ₜ* adelicLieStabilizer Y,
        (∀ x : adelicLieStabilizer X, ∀ t : AdelicGroupPoints k T.toGrp,
          AdelicGroupPoints.map k _ G i t = x.val.val →
          AdelicGroupPoints.map k _ G (e.hom ≫ j) t = (E x).val.val) ∧
        ∀ x : adelicLieStabilizer X,
          x.val ∈ principalLieStabilizer X ↔ (E x).val ∈ principalLieStabilizer Y

end Langlands.Endoscopy.LieGlobal
