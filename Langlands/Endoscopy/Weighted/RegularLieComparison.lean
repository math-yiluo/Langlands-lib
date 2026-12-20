import Langlands.Endoscopy.Weighted.RegularLieTower
import Langlands.Endoscopy.Weighted.StandardTransfer

/-! # Comparing reduction-normalized Lie towers across fields -/

noncomputable section
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard
open scoped NNReal

namespace Langlands.Endoscopy.Weighted

universe u v w s

namespace RegularLieTower

variable {A : BasedDatum} {Γ : Type w} [Group Γ] [Finite Γ] {r : Γ →* A.datum.Aut} {S : Set A.I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
  {b : RegularParameter π r S} {c : RegularParameter π' r S}

/-- Every node uses measures induced by one reduction Haar measure on the torus. -/
def ReductionMeasures (D : RegularLieTower b) (m : ∀ i, (D.sums.data i).Measures) : Prop :=
  ∃ dt, ReductionHaar D.e D.hT dt ∧ ∀ i, LieSumData.InducedByTorus (D.sums.ident i) dt (m i)

/-- Geometric support at each node, before integrating. -/
def Supported (D : RegularLieTower b) : Prop :=
  ∀ i a (g : (D.sums.data i).G), g • (D.sums.data i).point a ∈ (D.sums.data i).U → b.Integral

/-- Ordinary comparisons at the hyperspecial facet on a relation respecting
all immediate subtractions. The two towers may have different index types. -/
def ComparedAtFacet (D : RegularLieTower b) (E : RegularLieTower c) (q : ℕ) : Prop :=
  ∃ (m : ∀ i, (D.sums.data i).Measures) (n : ∀ j, (E.sums.data j).Measures)
    (R : D.sums.Index → E.sums.Index → Prop),
    D.ReductionMeasures m ∧ E.ReductionMeasures n ∧ R D.root E.root ∧
    D.sums.tower.Matches E.sums.tower R (fun _ _ => 1) ∧
    ∀ i j, R i j → ∃ (e : (D.sums.data i).C ≃ (E.sums.data j).C)
      (count dim : ℕ) (h : (D.sums.data i).C → ℝ≥0),
      (D.sums.data i).FacetComparison (m i) (E.sums.data j) (n j) e q count dim h

/-- Only integral matches require ordinary comparisons. Equality of the two
reduction masses is available to the comparison. -/
def OrdinaryComparison {k : Type v} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (D : ∀ b : RegularParameter π r S, RegularLieTower b)
    (E : ∀ c : RegularParameter π' r S, RegularLieTower c) : Prop :=
  ∀ b c, RegularParameter.Matches P Q b c → b.Integral → c.Integral →
    reductionMass (D b).e = reductionMass (E c).e → (D b).ComparedAtFacet (E c) (Nat.card k)

end RegularLieTower

/-- The label determines the positive-subgroup mass. On integral matches,
ordinary comparisons suffice for the stable value. Off the integral locus
geometric support forces vanishing independently over either field. -/
def RegularLieComparisonStatement {A : BasedDatum} {Γ : Type w} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I} {k : Type v} [Field k] [Finite k]
    {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (D : ∀ b : RegularParameter π r S, RegularLieTower b)
    (E : ∀ c : RegularParameter π' r S, RegularLieTower c) : Prop :=
  IsLevi A r S → IsUnit (Nat.card A.datum.weylGroup : AlgebraicClosure k) →
    (∀ b c, RegularParameter.Matches P Q b c → reductionMass (D b).e = reductionMass (E c).e) ∧
    (RegularLieTower.OrdinaryComparison P Q D E → ∀ b c, RegularParameter.Matches P Q b c →
      b.Integral → c.Integral → (D b).reductionValue = (E c).reductionValue) ∧
    (∀ b, (D b).Supported → ¬b.Integral → (D b).reductionValue = 0) ∧
    ∀ c, (E c).Supported → ¬c.Integral → (E c).reductionValue = 0

end Langlands.Endoscopy.Weighted
