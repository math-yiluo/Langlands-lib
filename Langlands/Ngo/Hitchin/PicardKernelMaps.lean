import Langlands.Ngo.Hitchin.PicardAffineRank

/-! # Maps from extension and reduction of structure group -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- Extension acts on the unframed groups. Forgetting the trivialization of a
reduction gives a homomorphism to its ordinary kernel. -/
def PicardKernelMapsStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k))) (J K : CommGroupScheme X.left)
    [IsAffineHom J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]
    (j : J ⟶ K) (P : UnframedPicardRepresentation X J) (Q : UnframedPicardRepresentation X K),
    ∃ e : P.group.toGrp ⟶ Q.group.toGrp,
      (∀ (T : Over (Spec (.of k))) (F : Bun X J.toGrp T) (H : Bun X K.toGrp T),
        FppfTorsor.Along ((GroupScheme.baseChange (family X T).hom).map
          (CommGroupScheme.groupHom j)) F H → P.point F ≫ e.hom.hom = Q.point H) ∧
      ∀ R : PicardKernelRepresentation X j, ∃ r : R.group.toGrp ⟶ kernel e,
        ∀ (T : Over (Spec (.of k))) (F : picardKernelFiber X j T),
          R.point F ≫ r.hom.hom ≫ (kernelι e).hom.hom =
            P.point (PicardKernelRepresentation.underlying F)

end Langlands.Ngo.Hitchin
