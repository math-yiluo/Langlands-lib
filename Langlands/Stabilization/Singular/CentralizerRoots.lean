import Langlands.Stabilization.Singular.RelativeRegular
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.IdentityComponent

/-! # Roots of connected point centralizers and the relative regularity test -/

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

set_option autoImplicit false

/-- The common torus lifts to the neutral centralizers, and the two lifted root sets
agree precisely at the relatively regular points. The full-centralizer formula also
applies to matches for which the second group is itself the centralizer. -/
def CentralizerRootsStatement : Prop :=
  ∀ (k : Type u) [Field k] (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (i : T.toGrp ⟶ G) (x : 𝟙_ _ ⟶ T.X),
    IsRelativelyRegular i i x ∧
    (∀ (C : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom C.X.hom]
      (c : C ⟶ G) (j : T.toGrp ⟶ C),
      (G.pointCentralizer (x ≫ i.hom.hom)).IsRepresentedBy c → j ≫ c = i →
      roots j = {α ∈ roots i | Lie.characterValue (A := k) α (toUnit _ ≫ x) = 1} ∧
      IsRelativelyRegular i j x) ∧
    ∀ [ConnectedSpace T.X.left]
      (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom]
      (j : T.toGrp ⟶ H), roots j ⊆ roots i →
      ∀ (C D : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom C.X.hom]
        [IsAffineHom D.X.hom] [Smooth C.X.hom] [Smooth D.X.hom] (c : C ⟶ G) (e : D ⟶ H),
        (G.pointCentralizer (x ≫ i.hom.hom)).IsRepresentedBy c →
        (H.pointCentralizer (x ≫ j.hom.hom)).IsRepresentedBy e →
        ∃ (a : T.toGrp ⟶ identityComponent C) (b : T.toGrp ⟶ identityComponent D),
          a ≫ identityComponentι C ≫ c = i ∧ b ≫ identityComponentι D ≫ e = j ∧
          roots a = {α ∈ roots i | Lie.characterValue (A := k) α (toUnit _ ≫ x) = 1} ∧
          roots b = {α ∈ roots j | Lie.characterValue (A := k) α (toUnit _ ≫ x) = 1} ∧
          (IsRelativelyRegular i j x ↔ roots a = roots b)

end Langlands.Stabilization.Singular
