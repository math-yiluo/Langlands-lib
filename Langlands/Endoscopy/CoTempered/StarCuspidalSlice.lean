import Langlands.Endoscopy.CoTempered.AubertLeviSlice

/-! # Supercuspidal quotients on restriction to a general linear factor -/

namespace Langlands.Endoscopy.CoTempered
open WeylBranchPieces GeneralLinear TwoFactorExistence
universe u g r

/-- A supercuspidal constituent of the restriction to the first factor of an admissible
product representation is a quotient of that restriction. -/
def StarCuspidalSliceStatement : Prop :=
  ∀ {E : Type u} [Field E] (T : LocalFieldData E) {n : ℕ}, 0 < n →
    ∀ {H : Type g} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
      {V X : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
      (W : Representation ℂ (GeneralLinear n E × H) V) (ρ : Representation ℂ (GeneralLinear n E) X),
      letI := T.topology
      IsAdmissible W → ρ.IsIrreducible → IsSupercuspidal ρ → IsSubquotient (first W) ρ →
        ∃ f : (first W).IntertwiningMap ρ, Function.Surjective f

end Langlands.Endoscopy.CoTempered
