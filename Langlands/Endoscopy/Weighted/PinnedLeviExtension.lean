import Langlands.Endoscopy.Weighted.DiagramAdjointFace

/-! # Extending the pinning of a cocharacter centralizer to the adjoint group -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open GroupScheme

/-- The ambient group has a pinned adjoint quotient in which the given
rational chamber of the Levi is the chamber of a standard face. -/
def PinnedLeviExtensionStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (H : GroupScheme (Spec (CommRingCat.of F))) (M : DiagramPinned F K)
    (i : M.group ⟶ H) (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ H),
    IsSemisimple H → M.RationalChamber → (Dynamic.centralizer χ).IsRepresentedBy i →
    ∃ (N : DiagramPinned F K) (W : LiePinnedCover M N) (e : H ≅ W.ambient),
      i ≫ e.hom = W.i ∧ Nonempty W.Face ∧
      M.pin.inclusion ≫ W.i ≫ W.π = CommGroupScheme.groupHom W.torus ≫ N.pin.inclusion

end Langlands.Endoscopy.Weighted
