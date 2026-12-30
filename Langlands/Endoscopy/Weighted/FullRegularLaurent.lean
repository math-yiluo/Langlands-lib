import Langlands.Endoscopy.Weighted.PinnedFullSupport

/-! # Regular support with full matching and Laurent Lie inputs -/

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection ValuativeRel OrbitalGerm

universe v e a b d s t u z k r f

/-- The regular sums and their corresponding forms in the original
normalizations, given full matching or geometric exclusion at each regular argument,
compatible models, facet independence and two Laurent Lie inputs. -/
def FullRegularLaurentStatement : Prop :=
  WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r} →
  ∀ {E : Type} [Field E] [ValuativeRel E] (U : ModelField E) [CharZero U.F] (N : ℕ),
    2 < ringChar (LocalField.ResidueField U.F) →
    WaldspurgerGood N (ringChar (LocalField.ResidueField U.F)) →
    StandardLaurentInput.{r} (LocalField.ResidueField U.F) N →
    PairedLaurentInput.{r} (LocalField.ResidueField U.F) N →
    ∀ (ι : Type f) (P : ι → InducedRegular.{a,b,d,0,e,0} U.F),
      (∀ i j, ∃ G : FullSupport.{v,e,a,b,d,s,t,u,z,k} U (P i) j,
        G.Models.{v,e,a,b,d,s,t,u,z,k,r} N) →
      RegularSupportIdentity (fun i => (P i).L.rows.regular)
        (fun i j => ((P i).sums j).endoscopic) (fun i j => ((P i).sums j).transferred) ∧
      ∃ h : ∀ i, (P i).Comparison,
        RegularData.OnRegular (fun i => (P i).toRegular (h i)) ∧
        (∀ i j, ((P i).toRegular (h i)).endoscopic ((P i).B.eval j.val) = ((P i).sums j).endoscopic ∧
          ((P i).toRegular (h i)).transferred ((P i).B.eval j.val) = ((P i).sums j).transferred) ∧
        ∀ i, ∀ δ ∈ regularSpan (P i).B (P i).L.rows.regular,
          ((P i).toRegular (h i)).endoscopic δ = ((P i).toRegular (h i)).transferred δ

end Langlands.Endoscopy.Weighted.Unramified
