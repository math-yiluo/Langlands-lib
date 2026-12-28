import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.SimplyConnected.Basic
import Langlands.GroupScheme.Torus.Maximal
import Mathlib.NumberTheory.NumberField.Basic

/-! # Anisotropic maximal tori in simply connected groups over number fields -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- Over a number field, a semisimple simply connected group admits an
anisotropic maximal torus. -/
def NumberFieldAnisotropicMaximalTorusStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsSimplyConnected G →
      ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G),
        IsMaximalTorus t ∧ IsAnisotropic T.toGrp

end Langlands.GroupScheme
