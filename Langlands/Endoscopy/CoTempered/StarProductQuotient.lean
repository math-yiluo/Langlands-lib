import Langlands.Representation.Smooth.IsotypicQuotient
import Langlands.Representation.Category.FiniteLengthHelpers

/-! # Retaining a prescribed first factor in an irreducible product quotient -/

namespace Langlands.Endoscopy.CoTempered
universe g h r

/-- An admissible irreducible quotient on restriction to the first group determines
one factor in some irreducible quotient of the original product representation. -/
def StarProductQuotientStatement : Prop :=
  ∀ {G : Type g} {H : Type h} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [TotallyDisconnectedSpace G]
    [TotallyDisconnectedSpace H] (W : SmoothRep.{0,max g h,r} ℂ (G × H))
    (ρ : SmoothRep.{0,g,r} ℂ G), W.HasFiniteLength → IsAdmissible W.representation →
    IsAdmissible ρ.representation → ρ.IsIrreducible →
    (∃ p : (restrictLeft W.representation).IntertwiningMap ρ.representation,
      Function.Surjective p) →
    ∃ τ : SmoothRep.{0,h,r} ℂ H, IsAdmissible τ.representation ∧ τ.IsIrreducible ∧
      ∃ q : W.representation.IntertwiningMap (outerTensor ρ.representation τ.representation),
        Function.Surjective q

end Langlands.Endoscopy.CoTempered
