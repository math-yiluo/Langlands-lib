import Langlands.Endoscopy.Outer.LocalTestStatement
import Langlands.Endoscopy.Outer.PinnedPhaseProof
import Langlands.Endoscopy.Outer.PureTransferProof
import Langlands.Endoscopy.Outer.DescentProof

/-! # Matching tests on the negative orthogonal component -/

namespace Langlands.Endoscopy.Outer

universe g o r

/-- Calibrate the split ray, isolate a matching Lie tensor, and descend it
at a common depth for the three finite families. -/
theorem localTest : LocalTestStatement.{g, o, r} := by
  intro F _ _ _ _ a b d L H K M O P ψ ϖ I J N _ _ _ π σ τ u v w
    _ _ _ _ _ hsplit hlie hlifts hπ hσ hτ
  obtain ⟨-, hpinned, splitA, splitB, splitC⟩ := hsplit
  obtain ⟨-, lawA, lawB, lawC, limB, limC, transfer, cutoffs, fourier⟩ := hlie
  obtain ⟨-, leadA, leadB, leadC⟩ := pinnedPhase P.A P.B P.C P.ray P.split
    O.factor a b P.t P.δ P.z lawA lawB lawC hpinned splitA splitB splitC
  have tensor := pureTransfer P.A P.B P.C P.ray P.split lawA lawB lawC
    limB limC transfer cutoffs leadA leadB leadC
  obtain ⟨calcD, calcE, calcG, jacD, jacE, jacG, lawD, lawE, lawG,
    orbD, orbE, orbG, insideD, insideE, insideG, outside, support⟩ := hlifts
  have scales (n : ℕ) : P.D.scale n = P.E.scale n * P.G.scale n := by
    rw [calcD.2.2 n, calcE.2.2 n, calcG.2.2 n, pow_add, mul_inv]
  obtain ⟨f, h, k, hsupp, hmatch, hf, hh, hk⟩ := descent P.A P.B P.C P.D P.E P.G
    P.coord (fun f => ∀ x ∈ L.identity, f x = 0)
    (evaluates π) (evaluates σ) (evaluates τ) u v w tensor fourier
    lawD lawE lawG insideD insideE insideG outside scales support
    (by rw [jacD]; exact hπ) (by simpa only [jacE, one_mul] using hσ)
    (by simpa only [jacG, one_mul] using hτ)
  refine ⟨f, h, k, hsupp, ?_, hf, hh, hk⟩
  intro t
  simpa only [orbD, orbE, orbG] using hmatch t

end Langlands.Endoscopy.Outer
