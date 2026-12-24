import Langlands.GroupScheme.Torus.FiniteGaloisCharacterDescent
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.Reductive.StarAction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Descent of a geometric torus embedding in a quasi-split group -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

/-- A Galois-stable conjugacy class of geometric identifications with a pinned
maximal torus contains an embedding defined over the ground field. -/
def PairTorusDescentStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom], IsQuasiSplit H →
    ∀ (d : GaloisPinningData F K H) (S : CommGroupScheme (Spec (CommRingCat.of F))),
    let C := GroupScheme.baseChange (algebraBaseMap F K)
    let T := CommGroupScheme.baseChange (algebraBaseMap F K)
    IsSplitTorus (T.obj S).toGrp → ∀ f : T.obj S ≅ T.obj d.torus,
    (∀ σ : K ≃ₐ[F] K, ∃ n : Over.mk (𝟙 _) ⟶ (C.obj H).X,
      C.map d.inclusion ≫ ((C.obj H).innerIso n).hom =
        CommGroupScheme.groupHom (f.inv ≫ galoisHomTransport σ f.hom) ≫ C.map d.inclusion) →
    ∃ (i : S.toGrp ⟶ H) (g : Over.mk (𝟙 _) ⟶ (C.obj H).X),
      C.map i = CommGroupScheme.groupHom f.hom ≫ C.map d.inclusion ≫ ((C.obj H).innerIso g).hom

end Langlands.Stabilization.Elliptic.GaloisTransfer
