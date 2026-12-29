import Langlands.Stabilization.Elliptic.QuasiSplitInnerIdentification
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain

namespace Langlands.Stabilization.Elliptic

open GroupScheme TwistedElliptic.InnerFormCochain
open scoped CategoryTheory.MonObj

/-- Refine the quasi-split inner form to the algebraic closure, then transport
each lift of its adjoint discrepancy into the original group. -/
theorem quasiSplitInnerIdentification : QuasiSplitInnerIdentificationStatement := by
  intro F _ G hG
  obtain ⟨Q⟩ := quasiSplitInnerFormExistence F G hG
  let j : Q.carrier →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  refine ⟨Q.model, Q.isQuasiSplit, ⟨⟨Q.localIso.refine (embPoint Q j), ?_⟩⟩⟩
  intro σ
  refine ⟨Q.localIso.toFun (embPoint Q j) (liftCochain Q j (σ.toAlgHom.comp j)), ?_⟩
  intro x
  have hx := comp_localIso Q j σ x
  rw [map_mul, map_mul, map_inv] at hx
  exact hx

end Langlands.Stabilization.Elliptic
