import Langlands.Endoscopy.Rigid.Global.EndoscopicCenter

/-! # The canonical embedding of the derived center in an endoscopic group -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Stabilization.Elliptic

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

/-- One closed central embedding over the number field agrees with all
geometric torus identifications induced by the dual embedding. -/
def EndoscopicCenterStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Langlands.Endoscopy.Global.Setting F)
    (D : S.Datum) (R : Langlands.Endoscopy.Global.Realization D)
    (B : CoverDiagram S.twist.star.G),
    ∃ z : kernel (B.d ≫ B.p) ⟶ R.group.G, IsClosedSubgroup z ∧ IsCentral z ∧
      ∀ (a : CompatibleChoices B.p) (b : Choice F R.group.G)
        (e : b.lattice (AlgebraicClosure F) ≃ₗ[ℤ] a.source.lattice (AlgebraicClosure F))
        (g : ComplexGL S.galoisL.n), g ∈ S.galoisL.dual →
        (∀ t : TorusDualPoints a.source,
          R.dualModel.embed b (t.comp e.toLinearMap.toAddMonoidHom.toMultiplicative) =
            g * S.dualModel.embed a.source t * g⁻¹) →
        ∃ Z : EndoscopicCenter B a R.group b e, Z.z = z

end Langlands.Endoscopy.Rigid.Global
