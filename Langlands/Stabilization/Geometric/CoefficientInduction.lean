import Langlands.Stabilization.Geometric.CoefficientSystem

/-! Existence and uniqueness of the simultaneous geometric coefficient families. -/

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- Recursion on the derived dimension and quasi-split status. The support of
the lower terms is a conclusion of the induction. -/
def CoefficientInductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (S : CoefficientSystem.{u,v,w,r} F),
    (∀ (i : ↥S.settings) (e : (S.transfers i).reps.Index),
      (S.next i e).val.G.inductionRank < i.val.G.inductionRank) ∧
    (S.Inputs →
      (∃! b, S.IsSolution b) ∧
      ∀ b, S.IsSolution b →
        (∀ i, S.Supported i (b i)) ∧
        CoefficientCase.ClosedUnderAuxiliaries (Set.range fun i => S.problem i (b i)) ∧
        (∀ (P : CoefficientCase.{u,v,w,r} F → Prop),
          (∀ i, (∀ e, P (S.problem (S.next i e) (b (S.next i e)))) →
            P (S.problem i (b i))) →
          ∀ i, P (S.problem i (b i))))

end Langlands.Stabilization.Geometric
