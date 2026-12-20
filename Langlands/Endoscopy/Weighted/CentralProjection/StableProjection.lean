import Langlands.Endoscopy.Weighted.CentralProjection.ModelComparison
import Langlands.Endoscopy.Weighted.CentralProjection.ParameterTower

/-! # Central projection through the proper elliptic subtractions -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.CentralProjection

open Nonstandard Module ValuativeRel

universe i v u t

/-- The nodes actually reached by successive proper elliptic parameters
from the ambient group, with the Levi fixed throughout. -/
inductive Reached {I T : Type*} [CommGroup T] (A : CorootSystem I T) (M : Set I) :
    Node M → Prop where
  | ambient : Reached A M ⟨Set.univ, Set.subset_univ _⟩
  | next {R : Node M} : Reached A M R → ∀ s : A.Proper R, Reached A M (A.child R s.val.val)

variable {E : Type u} [Field E] [ValuativeRel E]

/-- One projection and its induced pairs. The action on the based datum
factors through the given finite group. No models are requested at
subsets which do not occur in the recursion. -/
structure ProjectionFamily (K : ModelField E) (D : BasedDatum.{i,v,v}) (x : D.X →+ E) where
  Δ : Type t
  [group : Group Δ]
  [finite : Fintype Δ]
  ρ : Δ →* D.datum.Aut
  based : ∀ g, (ρ g).indexEquiv '' D.simple = D.simple
  M : Set D.I
  node : ∀ R : Node M, Reached (originalSystem D ρ) M R → ProjectionNode K D R.val x

attribute [instance] ProjectionFamily.group ProjectionFamily.finite

namespace ProjectionFamily

variable {K : ModelField E} {D : BasedDatum.{i,v,v}} {x : D.X →+ E}
  (W : ProjectionFamily.{i,v,u,t} K D x)

abbrev A := originalSystem D W.ρ
abbrev B := coverSystem D W.ρ
abbrev Active := Reached W.A W.M

def initial := W.node _ .ambient

open Classical in
def originalValue (R : Node W.M) : ℂ :=
  if h : W.Active R then (W.node R h).original else 0

open Classical in
def coverValue (R : Node W.M) : ℂ :=
  if h : W.Active R then (W.node R h).cover else 0

/-- The actual positive components are independent of the path down
the tower, and the lattice tests and the class sums compare at every step. -/
def NodeComparison : Prop :=
  ∀ (R : Node W.M) (h : W.Active R),
    let N := W.node R h
    Splits (centralPull D) x N.a N.component ∧
      N.a = W.initial.a ∧ N.component = W.initial.component ∧
      Positive N.a ∧ Positive N.component ∧ N.toralCover ∧ N.unitTestEq ∧ N.original = N.cover

/-- The two stable functions agree at all reached nodes, for arbitrary
extensions of the two class sums away from these nodes. -/
def StableComparison : Prop :=
  W.A.HasFiniteLifts W.M ∧ W.B.HasFiniteLifts W.M ∧
  ∀ (hA : W.A.HasFiniteLifts W.M) (hB : W.B.HasFiniteLifts W.M),
    (W.A.tower hA).Matches (W.B.tower hB) Eq (fun _ _ => 1) ∧
    (W.A.tower hA).stable W.originalValue ⟨Set.univ, Set.subset_univ _⟩ =
      (W.B.tower hB).stable W.coverValue ⟨Set.univ, Set.subset_univ _⟩ ∧
    ∀ (J L : Node W.M → ℂ),
      (∀ R h, J R = (W.node R h).original) →
      (∀ R h, L R = (W.node R h).cover) →
      ∀ R, W.Active R → (W.A.tower hA).stable J R = (W.B.tower hB).stable L R

end ProjectionFamily

/-- The version of central projection with a positive toral argument. -/
def StableProjectionStatement : Prop :=
  ∀ {E : Type u} [Field E] [ValuativeRel E] (p : ℕ)
    [CharP (IsLocalRing.ResidueField (valuation E).integer) p], p.Prime →
    ∀ {K : ModelField E} {D : BasedDatum.{i,v,v}} {x : D.X →+ E}
      (W : ProjectionFamily.{i,v,u,t} K D x), finrank ℤ D.X + 1 < p →
      Positive x → W.NodeComparison ∧ W.StableComparison

end Langlands.Endoscopy.Weighted.CentralProjection
