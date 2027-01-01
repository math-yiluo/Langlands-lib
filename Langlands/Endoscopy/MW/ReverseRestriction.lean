import Langlands.Endoscopy.MW.LeviTransport

/-! # Restricting an endoscopic datum to a specified twisted Levi -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data

universe u

/-- Identify the exact restriction in a prescribed twisted subgroup. For a
joint Levi the original normalized product returns its Levi datum up to
central translation precisely in the elliptic case. -/
def ReverseRestrictionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (E : EndoscopicDatum L a) (C : DatumLevi E)
    (M : DualSubgroup L),
    (C.reverseGroup = M.group ∧ C.reverseSpace = M.embedding.space ↔
      ∃! R : EndoscopicDatum M.model a, C.IsReversePair ⟨M.embedding, R⟩) ∧
    (M.IsJointLevi → ∀ D : EndoscopicDatum M.model a, D.group = C.group →
      E.s * D.s⁻¹ ∈ center M.model.toMatrixLGroup →
      (D.IsElliptic ↔ ∃ R : EndoscopicDatum M.model a,
        C.IsReversePair ⟨M.embedding, R⟩ ∧ R.IsEquivalence D 1))

end Langlands.Endoscopy.MW
