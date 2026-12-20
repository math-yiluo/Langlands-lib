import Langlands.Endoscopy.Weighted.RegularLieComparison
import Langlands.Endoscopy.Weighted.OrdinaryMatching

/-! # Ordinary terms on regular stable towers in common cocharacter coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalDuality Representation
open scoped CategoryTheory.MonObj NNReal

namespace RegularLieTower

variable {A : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {k : Type*} [Field k] [Finite k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ} {P : LabelField π₀ π} {Q : LabelField π₀ π'}
  {r : Γ →* A.datum.Aut} {S : Set A.I} {l : ToralLabel A (AlgebraicClosure k)}
  {b : RegularParameter π r S} {c : RegularParameter π' r S}

/-- The labelled chart uses the given point and character coordinates up to
the same Levi Weyl change. -/
def Aligned (D : RegularLieTower b) (Z : LabelledChart P r S l D.T) : Prop :=
  ∃ w : leviWeyl A S, weylPoint w.val (P.tame.geometricPoint Z.point) = D.X ∧
    Z.characters = w.val.trans D.e

/-- The ordinary class sets are presented by their individual indices. Only
the terms with a common cocharacter lift have to be compared. -/
def CommonFacets (D : RegularLieTower b) (E : RegularLieTower c)
    (Z : LabelledChart P r S l D.T) (W : LabelledChart Q r S l E.T)
    (i : D.sums.Index) (j : E.sums.Index)
    (m : (D.sums.data i).Measures) (n : (E.sums.data j).Measures) : Prop :=
  ∃ (f : (D.sums.data i).C → Coinvariants (torusAction F (SeparableClosure F) D.T))
    (g : (E.sums.data j).C → Coinvariants (torusAction L (SeparableClosure L) E.T))
    (count dim : ℕ),
    IsOrdinaryIndex (Submodule.span ℤ (A.datum.coroot '' S)) Z.projection f ∧
    IsOrdinaryIndex (Submodule.span ℤ (A.datum.coroot '' S)) W.projection g ∧
    0 < count ∧ ∀ a a' y, y ∈ Submodule.span ℤ (A.datum.coroot '' S) →
      Z.projection y = f a → W.projection y = g a' →
      (D.sums.data i).facetTerm m (hyperspecialMass (Nat.card k) count dim)
          (compactRatio D.e D.hT) a =
        (E.sums.data j).facetTerm n (hyperspecialMass (Nat.card k) count dim)
          (compactRatio E.e E.hT) a'

end RegularLieTower

/-- A common stable label provides charts, compatible compact volumes and
the correspondence of ordinary indices throughout the two recursions. -/
def RegularFacetStatement {A : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I} {k : Type*} [Field k] [Finite k]
    {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    {b : RegularParameter π r S} {c : RegularParameter π' r S}
    (D : RegularLieTower b) (E : RegularLieTower c) : Prop :=
  IsLevi A r S → IsUnit (Nat.card A.datum.weylGroup : AlgebraicClosure k) →
    RegularParameter.Matches P Q b c →
    (∃ (l : ToralLabel A (AlgebraicClosure k)) (Z : LabelledChart P r S l D.T)
      (W : LabelledChart Q r S l E.T), D.Aligned Z ∧ E.Aligned W) ∧
    (∃ m, D.ReductionMeasures m) ∧ (∃ n, E.ReductionMeasures n) ∧
    compactRatio D.e D.hT = compactRatio E.e E.hT ∧
    ∀ {l : ToralLabel A (AlgebraicClosure k)} (Z : LabelledChart P r S l D.T)
      (W : LabelledChart Q r S l E.T),
      (∀ x y, Z.projection x = Z.projection y ↔ W.projection x = W.projection y) ∧
      ∀ m n (R : D.sums.Index → E.sums.Index → Prop),
        D.ReductionMeasures m → E.ReductionMeasures n → R D.root E.root →
        D.sums.tower.Matches E.sums.tower R (fun _ _ => 1) →
        (∀ i j, R i j → D.CommonFacets E Z W i j (m i) (n j)) →
        D.ComparedAtFacet E (Nat.card k)

end Langlands.Endoscopy.Weighted
