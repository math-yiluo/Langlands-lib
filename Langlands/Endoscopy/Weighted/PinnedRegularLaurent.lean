import Langlands.Endoscopy.Weighted.PinnedPositiveSupport
import Langlands.Endoscopy.Weighted.LaurentInputs

/-! # Regular support with transported Haar measures and Laurent Lie inputs -/

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection ValuativeRel OrbitalGerm

universe v e a b d s t u z k r f

/-- The regular sums and their corresponding forms in the original
normalizations, given pointwise geometric data and two Lie inputs. -/
def PinnedRegularLaurentStatement : Prop :=
  WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r} →
  ∀ {E : Type} [Field E] [ValuativeRel E] (U : ModelField E) [CharZero U.F] (N : ℕ),
    2 < ringChar (LocalField.ResidueField U.F) →
    WaldspurgerGood N (ringChar (LocalField.ResidueField U.F)) →
    StandardLaurentInput.{r} (LocalField.ResidueField U.F) N →
    PairedLaurentInput.{r} (LocalField.ResidueField U.F) N →
    ∀ (ι : Type f) (P : ι → InducedRegular.{a,b,d,0,e,0} U.F),
      (∀ i j, Nonempty (PinnedPositiveSupport.{v,e,a,b,d,s,t,u,z,k,r} U (P i) j N)) →
      RegularSupportIdentity (fun i => (P i).L.rows.regular)
        (fun i j => ((P i).sums j).endoscopic) (fun i j => ((P i).sums j).transferred) ∧
      ∃ h : ∀ i, (P i).Comparison,
        RegularData.OnRegular (fun i => (P i).toRegular (h i)) ∧
        (∀ i j, ((P i).toRegular (h i)).endoscopic ((P i).B.eval j.val) = ((P i).sums j).endoscopic ∧
          ((P i).toRegular (h i)).transferred ((P i).B.eval j.val) = ((P i).sums j).transferred) ∧
        ∀ i, ∀ δ ∈ regularSpan (P i).B (P i).L.rows.regular,
          ((P i).toRegular (h i)).endoscopic δ = ((P i).toRegular (h i)).transferred δ

end Langlands.Endoscopy.Weighted.Unramified
