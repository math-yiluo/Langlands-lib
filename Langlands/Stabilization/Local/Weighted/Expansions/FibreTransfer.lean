import Langlands.Stabilization.Local.Weighted.Expansions.NormFibre
import Langlands.Stabilization.Local.Weighted.Expansions.FibreFactors

/-! # The transfer diagram on an inner twisting fibre -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped _root_.CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

set_option maxHeartbeats 2400000 in
/-- In the inner case the two determinant corrections are one. The restriction
on stable tests is independent of the transfers. A single scalar adjusts an
arbitrary initial normalization on the smaller space. -/
def FibreTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X H : SourceSpace F} {Y Z : StableSpace F}
    {A : CompactInclusion X H} {B : AuxiliaryFibre Y Z}
    {m : LocalMatching X Y} {n : LocalMatching H Z},
    GeometricallyInner X.α → GeometricallyInner H.α →
    NormFibre A B m n → FibreFactors A B m n →
    m.N.det = 1 ∧ n.N.det = 1 ∧
    ∃ (c : ℂˣ) (res : Z.tests.Q →ₗ[ℂ] Y.tests.Q),
      (FibreAnchor A B m n → c = 1) ∧
      (∀ p v, Y.tests.eval p (res v) = Z.tests.eval (B.point p) v) ∧
      (∃ D : TestRestriction X H, D.i = A.i ∧ D.j = A.j) ∧
      ∀ (D : TestRestriction X H), D.j = A.j →
        ∀ (T : X.tests.Q →ₗ[ℂ] Y.tests.Q) (U : H.tests.Q →ₗ[ℂ] Z.tests.Q),
          m.rows.IsTransfer T → n.rows.IsTransfer U →
            ∀ v, (c : ℂ) • T (D.res v) = res (U v)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.FibreTransferStatement
