import Langlands.Stabilization.Ordinary.Local.AdjointTwistExtension
import Langlands.Stabilization.Ordinary.Local.TorusAdjointSelection

/-! # Changing the reference group of a scalar-extended marked twist -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison Langlands.Galois
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

/-- Transport a marked inner form along a field embedding and compatible
identifications of the reference group, adjoint quotient and marked torus. -/
def MarkedTwistTransportStatement : Prop :=
  ∀ (F L : Type) [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
    (emb : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (G A : GroupScheme (Spec (CommRingCat.of F))) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (q : G ⟶ A) (i : T.toGrp ⟶ G) (X : MarkedLocalTwist F q i), IsConnectedReductive X.J →
    let V := GroupScheme.baseChange (baseMap F L)
    let C := GroupScheme.baseChange (baseMap L (AlgebraicClosure L))
    let R := CommAlgCat.of L (AlgebraicClosure L)
    ∀ (G' A' : GroupScheme (Spec (CommRingCat.of L))) (T' : CommGroupScheme (Spec (CommRingCat.of L)))
      (q' : G' ⟶ A') (i' : T'.toGrp ⟶ G') (u : V.obj G ≅ G') (a : V.obj A ≅ A')
      (t : T'.toGrp ≅ V.obj T.toGrp), IsAdjointQuotient q' →
      V.map q ≫ a.hom = u.hom ≫ q' → t.hom ≫ V.map i ≫ u.hom = i' →
      ∃ (Y : MarkedLocalTwist L q' i') (f : V.obj X.J ≅ Y.J),
        t.hom ≫ V.map X.k ≫ f.hom = Y.k ∧
        C.map f.hom ≫ Y.l.hom = (extendTwistChart emb X.l).hom ≫ C.map u.hom ∧
        (∀ σ, Y.b.val σ = (V.obj A).affinePointsTarget a.hom R
          (extendTwistPoint emb A (X.b.val (decompositionHom L emb σ)))) ∧
        (X.b.val = 1 → Y.b.val = 1)

end Langlands.Stabilization.Ordinary.Local
