import Langlands.Endoscopy.Classification.LocalPrincipalBlock
import Langlands.Representation.Classification.FiniteLengthProof

namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open PrincipalCuts TwistedAubert Aubert Aubert.ActualCutComplex
universe u v w i g r o a b d

set_option maxHeartbeats 1000000 in
/-- Each reflection-stable cut gives a twisted Levi chart in target coordinates
with admissible normalized Jacquet representation. -/
theorem cutLevi : CutLeviStatement.{u, v, w, i, g, r, o, a, b, d} := by
  intro W _ _ K B D x z p _ E H Y hθ s hs
  let := H.topology
  let S := Aubert.ActualCutComplex.shape s
  have hc : Continuous (D.gl x).twist := by
    have he : ⇑(D.gl x).twist = Y.target ∘ Y.X.θ ∘ Y.target.symm := by
      funext g
      simp only [Function.comp_apply, Y.newTwist, Y.target.apply_symm_apply]
    rw [he]
    exact Y.target.continuous.comp (Y.X.θ.continuous.comp Y.target.symm.continuous)
  let θ : (D.gl x).glGroup.X ≃ₜ* (D.gl x).glGroup.X :=
    { toMulEquiv := (D.gl x).twist
      continuous_toFun := hc
      continuous_invFun := by
        have he : ⇑(D.gl x).twist.symm = ⇑(D.gl x).twist := by
          funext g
          apply (D.gl x).twist.injective
          rw [MulEquiv.apply_symm_apply, hθ g]
        change Continuous ⇑(D.gl x).twist.symm
        rw [he]
        exact hc }
  have he : ∀ g, Y.target.symm (θ (Y.target g)) = Y.X.θ g := fun g =>
    (congrArg Y.target.symm (Y.newTwist g).symm).trans (Y.target.symm_apply_apply _)
  have hl : ∀ g ∈ S.leviSubgroup E.Carrier, Y.target.symm (θ (Y.target g)) ∈ S.leviSubgroup E.Carrier := by
    intro g hg
    rw [he]
    exact (Y.X.m.levi s g).mp (by rw [hs]; exact hg)
  have hu : ∀ g ∈ S.unipotentSubgroup E.Carrier,
      Y.target.symm (θ (Y.target g)) ∈ S.unipotentSubgroup E.Carrier := by
    intro g hg
    rw [he]
    exact (Y.X.m.radical s g).mp (by rw [hs]; exact hg)
  obtain ⟨τ, P, hi, hr⟩ := exists_block H S (G := (D.gl x).glGroup) θ hθ Y.target hl hu
  refine ⟨⟨blockGroup H S, ContinuousMulEquiv.refl (S.Levi E.Carrier), τ, P, hi, hr, ?_⟩⟩
  exact FiniteLengthAssembly.isAdmissible_normalizedJacquet H S (action H Y.X.A)
    (glFiniteLengthAdmissibility E H x.G.degree Y.X.A Y.X.finite)

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
