import Langlands.Stabilization.Singular.RamifiedSpherical
import Langlands.Stabilization.Singular.PinnedEvaluation
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus

/-! # Integral position of the pinned torus chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Singular
open GroupScheme Endoscopy.Weighted
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- A closed relative torus of the model with the specified generic fibre
realizes the pinned character chart in integral position. -/
def IntegralPositionStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (M : DiagramPinned F (AlgebraicClosure F)) (N : IntegralModel ↥𝒪[F] F M.group)
    (T : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (i : T.toGrp ⟶ N.group),
    RelativeTorus.IsTorus T.toGrp → IsClosedSubgroup i →
    ∀ e : (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T ≅ M.pin.torus,
    N.genericTorusMap T i = CommGroupScheme.groupHom e.hom ≫ M.pin.inclusion →
    ∀ P, IsPinnedEvaluation M P → HasIntegralPosition N P

end Langlands.Stabilization.Singular
