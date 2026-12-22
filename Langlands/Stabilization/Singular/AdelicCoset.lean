import Langlands.Stabilization.Elliptic.AdelicTorusDuality
import Langlands.GroupScheme.SimplyConnected.Basic
import Langlands.Global.AdelicGroupLocalPoints

/-! # Fixed cosets of the diagonal geometric points -/

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry GroupScheme Global Elliptic
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false

/-- Descent of a diagonal coset in the simply connected group in §6.2. -/
def AdelicCosetStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (D : GroupScheme (Spec (CommRingCat.of F))), IsSimplyConnected D →
    ∀ g : OverAdeles F D,
      (∀ σ : Gal(AlgebraicClosure F/F),
        g * (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) D σ g)⁻¹ ∈
          (geometricDiagonal F D).range) ↔
      ∃ (p : Lie.AffinePoints D (AlgebraicClosure F)) (a : AdelicGroupPoints F D),
        g = geometricDiagonal F D p * TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) D a

end Langlands.Stabilization.Singular
