import Langlands.Endoscopy.Weighted.RegularGeometry

/-! # Strongly regular reduction from covers and the two Lie inputs -/

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie ValuativeRel

universe v w e k a b d s t u z r f

/-- The regular identity and its evaluation on distributions, for families
with cover presentations and bounded local models at every compact argument. -/
def RegularCoverStatement : Prop :=
  CoverReductionStatement.{0} → CoverTorusMeasuresStatement.{0} →
  WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r} →
  ∀ {E : Type} [Field E] [ValuativeRel E] (U : ModelField E) [CharZero U.F] (N : ℕ),
    2 < ringChar (LocalField.ResidueField U.F) →
    WaldspurgerGood N (ringChar (LocalField.ResidueField U.F)) →
    ∀ (ι : Type f) (P : ι → InducedRegular.{a,b,d,0,e,0} U.F)
      (G : ∀ i j, RegularGeometry.{v,w,e,k,a,b,d,s,t,u,z,r} U (P i) j N),
    (∀ i j, (G i j).StandardSource) →
    (∀ i j, (G i j).PairedSource) →
    RegularSupportIdentity (fun i => (P i).L.rows.regular)
      (fun i j => ((P i).sums j).endoscopic) (fun i j => ((P i).sums j).transferred) ∧
    ∃ h : ∀ i, (P i).Comparison,
      RegularData.OnRegular (fun i => (P i).toRegular (h i)) ∧
      ∀ i j, ((P i).toRegular (h i)).endoscopic ((P i).B.eval j.val) = ((P i).sums j).endoscopic ∧
        ((P i).toRegular (h i)).transferred ((P i).B.eval j.val) = ((P i).sums j).transferred

end Langlands.Endoscopy.Weighted.Unramified
