import Langlands.Stabilization.Conventions.Hyperspecial
import Langlands.Endoscopy.Weighted.DiagramLieParameter

/-! # Splitting over the maximal unramified extension and the star action -/

noncomputable section
namespace Langlands.Stabilization.Singular
open GroupScheme Endoscopy.Weighted LocalGalois.Separable
set_option autoImplicit false

/-- For a quasi-split group, splitting over the maximal unramified extension
is detected by the star action for any choice of the pinned maximal torus. -/
def StarUnramifiedStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (H : DiagramPinned F (AlgebraicClosure F)), IsQuasiSplit H.group →
    ∀ φ : SeparableClosure F ≃ₐ[F] AlgebraicClosure F,
      Conventions.groupUnramified H.group ↔
        ∀ τ : separableInertia F, H.pin.starAction ((φ.symm.trans τ.val).trans φ) = 1

end Langlands.Stabilization.Singular
