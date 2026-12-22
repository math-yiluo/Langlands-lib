import Langlands.Stabilization.Singular.AdelicCoset
import Langlands.Stabilization.Elliptic.AdelicFibre

/-! # A fixed transporter class and an adelic conjugator to a rational section -/

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme Global Elliptic
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The fixed class condition on the transporter in the simply connected
group. A transporter over the geometric adeles is assumed to exist. -/
def FixedTransporterStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (D G : GroupScheme (Spec (CommRingCat.of F))) (d : D ⟶ G),
    IsSimplyConnected D → IsConnectedReductive G →
    ∀ (y : Lie.AffinePoints G (AlgebraicClosure F)) (γA : AdelicGroupPoints F G),
      let dB := D.affinePointsTarget d (CommAlgCat.of F (AlgebraicClosure F ⊗[F] Adeles F))
      let dA := D.affinePointsTarget d (CommAlgCat.of F (Adeles F))
      let X := fun g : OverAdeles F D =>
        dB g * TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) G γA * (dB g)⁻¹ =
          geometricDiagonal F G y
      (∃ g, X g) →
        ((∃ g, X g ∧ ∀ σ : Gal(AlgebraicClosure F/F),
          g * (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) D σ g)⁻¹ ∈
            (geometricDiagonal F D).range) ↔
        ∃ (a : AdelicGroupPoints F D) (x : SectionPoints F G),
          dA a * γA * (dA a)⁻¹ = extendSection F G (Adeles F) x)

end Langlands.Stabilization.Singular
