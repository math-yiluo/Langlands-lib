import Langlands.Endoscopy.MW.LeviTransport

/-! # Conjugating the ambient datum and its embedded Levis -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data
open scoped Pointwise

universe u

/-- The ambient dual group acts by exact conjugation, preserving the
actual cocycle. Each conjugation transports the embedded Levi indices. -/
def DatumConjugationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (a : W → ComplexGL L.n),
    ∃ ρ : L.dual →* Equiv.Perm (EndoscopicDatum L a), ∀ x : L.dual, ∀ E,
      let F := ρ x E
      F.s = MulAut.conj x.val E.s ∧ F.cocycle = E.cocycle ∧ E.IsEquivalence F x.val ∧
      ∃ t : DatumLevi E ≃ DatumLevi F, ∀ C,
        (t C).group = ConjAct.toConjAct (x.val, (1 : W)) • C.group ∧
        (t C).reverseGroup = ConjAct.toConjAct (x.val, (1 : W)) • C.reverseGroup ∧
        (t C).reverseSpace = MulAut.conj (x.val, (1 : W)) '' C.reverseSpace

end Langlands.Endoscopy.MW
