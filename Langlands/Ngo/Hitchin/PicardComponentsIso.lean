import Langlands.Ngo.Hitchin.PicardProduct

/-!
# Picard components under isomorphisms of curves

A change of presentation of the same geometric curve in the comparison
of Ngô §§5.5 and 6.1 acts on components by pullback of torsors.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Hitchin

/-- An isomorphism of curves over a field and an identification of the
pulled-back group induce a bijection on Picard components. It preserves
contracted product addition when the groups are affine over the curves. -/
def PicardComponentsIsoStatement : Prop :=
  ∀ (K : Type u) [Field K] (X Y : Over (Spec (CommRingCat.of K))) (b : X ≅ Y)
    (G : CommGroupScheme X.left) (H : CommGroupScheme Y.left)
    (i : (GroupScheme.baseChange b.hom.left).obj H.toGrp ≅ G.toGrp),
    ∃ e : picardComponents Y H ≃ picardComponents X G,
      (∀ P : FppfTorsor H.toGrp,
        e (picardClass Y H P) = picardClass X G ((P.pullback b.hom.left).changeGroup i)) ∧
      ∀ [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (p q : picardComponents Y H),
        e (p + q) = e p + e q

end Langlands.Ngo.Hitchin
