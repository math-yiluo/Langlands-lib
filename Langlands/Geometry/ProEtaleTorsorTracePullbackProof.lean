import Langlands.Geometry.ProEtaleTorsorTracePullback
import Langlands.Geometry.ProEtaleGaloisTracePullback
import Langlands.Geometry.ProEtaleGaloisActionUnitTransportProof

universe u

set_option autoImplicit false

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleTorsorTrace

/-- The norm formula for a geometric torsor follows by taking the Galois action
to be the inverse deck action and reindexing along inversion. -/
theorem proEtaleTorsorTracePullback : ProEtaleTorsorTracePullbackStatement.{u} := by
  intro ℓ _ Ω _ _ _ X Γ _ _ Q hQ M
  have : IsFinite Q.V.hom := hQ.2.1
  have : IsFinite (torsorProjection X Q).left := hQ.2.1
  have : Etale (torsorProjection X Q).left := Q.V.prop
  have : Surjective (torsorProjection X Q).left := ⟨hQ.2.2.1⟩
  have h := proEtaleGaloisTrace_comp_compactPullback ℓ (galoisActionUnitTransport ℓ)
    (torsorProjection X Q) (deck_inv_comp Q) (deck_inv_comp_deck_inv Q)
    (isGaloisAction_deck_inv Q hQ) M
  rw [compactPullback_app] at h
  refine h.trans ?_
  refine Fintype.sum_equiv (Equiv.inv Γ) _ _ fun a => ?_
  unfold compactPullbackOverEndOfComp
  dsimp only
  rw [compactPullback_app]
  rfl

end Langlands.Geometry.LambdaAdicRealization
