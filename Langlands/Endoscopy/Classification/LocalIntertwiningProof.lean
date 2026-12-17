import Langlands.Endoscopy.Classification.LocalIntertwiningStatement

/-! # The local intertwining distribution and the shifted packet sum -/

namespace Langlands.Endoscopy.Classification

/-- Under ECR2, the full distributional relation amounts to compatibility
and the equality of the two occurrence sums in the order of AGIKMS §1.10. -/
theorem localIntertwining : LocalIntertwiningStatement := by
  intro W _ _ K B D R x hecr d characters
  have hd : d ≠ 0 := by
    unfold d
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  have htrace (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group) :
      d * R.value p z f = R.traceSum p z f := by
    rw [PacketTable.Transfers.Operators.value, ← mul_assoc, mul_inv_cancel₀ hd, one_mul,
      PacketTable.Transfers.Operators.traceSum]
    refine Finset.sum_congr rfl ?_
    intro j _
    let c := (B.packet p.residual).toSupport j
    let A := Character.finiteRankIntegratedAction (B.group x).haar (R.ind p c) (R.adm p c) f
    let T := (R.selfMap p z c).toLinearMap
    exact (BaseChange.twistedDistribution_apply (B.group x).haar (R.ind p c) (R.adm p c) T f).trans
      (FiniteRankEnd.trace_comp_of_hasNoetherianRange A.val A.property T).symm
  have hpacket (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group) :
      d * B.S.distribution (B.P x) (B.packet x) (p.component z + (B.P x).sArthur) f =
        characters p z f :=
    B.S.distribution_shift (B.packet x) (p.component z) f
  have hcompare (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group) :
      B.S.distribution (B.P x) (B.packet x) (p.component z + (B.P x).sArthur) f = R.value p z f ↔
        characters p z f = R.traceSum p z f := by
    rw [← hpacket p z f, ← htrace p z f, mul_right_inj' hd]
  constructor
  · intro p z f
    refine ⟨htrace p z f, ?_⟩
    intro hf E h hh
    have hs := (B.S.support_shift (B.P x) (p.component z) f).mpr hf
    exact (congrArg (d * ·) (hecr _ f hs h hh)).trans (hpacket p z f)
  · constructor
    · rintro ⟨hc, halir⟩
      exact ⟨hc, fun p z f => (hcompare p z f).mp (halir p z f).1⟩
    · rintro ⟨hc, heq⟩
      refine ⟨hc, ?_⟩
      intro p z f s
      have hp := (hcompare p z f).mpr (heq p z f)
      exact ⟨hp, fun hf h hh => (hecr s f hf h hh).trans hp⟩

end Langlands.Endoscopy.Classification
