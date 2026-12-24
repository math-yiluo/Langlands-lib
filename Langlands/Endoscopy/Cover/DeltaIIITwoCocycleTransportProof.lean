import Langlands.Endoscopy.Cover.ChiEmbeddingTransportProof

/-! # Transport of the cocycle defining `Δ_III₂`

Both χ-data embeddings of Langlands–Shelstad §3.5 keep their matrix parts under
transport. The dual torus isomorphism also intertwines the two Weil actions.
-/

set_option autoImplicit false

namespace Langlands.Endoscopy.Cover

open TransferFactor

universe u v v' w w' x y

/-- Transport of the comparison of χ-data embeddings, the 1-cocycle law and the
Weil action along the same isomorphism of cocharacter lattices. -/
theorem deltaIIITwoCocycleTransport :
    DeltaIIITwoCocycleTransportStatement.{u, v, v', w, w', x, y} := by
  intro W _ _ L aL D Γ _ Γ' _ q q' ι _ ιH _ X X' _ _ Y Y' _ _ ρX ρY ρX' ρY' P P' PH PH'
    eX eY h hH b b' bH bH' hb hbH χ χ' hχ j j' hj x xH s₀ sH a
  have hact : ∀ w t, dualTransport eY (TransferFactor.dualAct q ρY w t) =
      TransferFactor.dualAct q' ρY' w (dualTransport eY t) := h.dualTransport_galois
  refine ⟨?_, ?_, hact⟩
  · have g := chiEmbeddingTransport W Γ Γ' q q' ι X X' Y Y' ρX ρY ρX' ρY' P P' eX eY h
      b b' hb L.n L.group χ χ' hχ j j' hj x s₀
    have d := chiEmbeddingTransport W Γ Γ' q q' ιH X X' Y Y' ρX ρY ρX' ρY' PH PH' eX eY hH
      bH bH' hbH L.n D.group χ χ' hχ j j' hj xH sH
    simp only [IsDeltaIIITwoCocycle, g.1, d.1, g.2, d.2, hj]
  · have hleft : Function.LeftInverse (dualTransport eY.symm) (dualTransport eY) :=
      dualTransport_symm_dualTransport eY
    unfold TransferFactor.IsDualCocycle
    refine forall_congr' fun w => forall_congr' fun w' => ?_
    rw [← hact, ← map_mul, hleft.injective.eq_iff]

end Langlands.Endoscopy.Cover
