import Langlands.Stabilization.Descent.NonstandardScalarIdentity

/-! # Simultaneous choice of the common charts of III.6.3 -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Endoscopy.Nonstandard Nonstandard

universe u

namespace DescentEndpoint

variable {F : Type} [Field F]

/-- The simply connected covers are presented in the same pin, with
identity rational cocharacter map. -/
inductive Identity : ∀ {G B : Pinned F}, Triple G B → Prop where
  | common {G : Pinned F} (T : Triple G G) (fixed : ∀ y, T.j.push y = y) : Identity T

/-- Specify one measured model per designated identity triple and good
set of places, independently of the tests and the branch of descent. -/
structure CommonCharts where
  uses : ∀ {K : Type} [Field K] [NumberField K] {G H : Pinned K},
    Triple G H → Finset (Place K) → Prop
  common : ∀ {K : Type} [Field K] [NumberField K] {G : Pinned K}
    (T : Triple G G) (V : Finset (Place K)), GoodPlaces T V → uses T V →
      (∀ y, T.j.push y = y) → SelfComparison.{u} T V

/-- The selected presentation agrees with the designated model on both sides. -/
def CommonCharts.Realizes (D : CommonCharts.{u}) (N : Presentations.{u}) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {G : Pinned K}
    (T : Triple G G) (V : Finset (Place K)) (h : GoodPlaces T V) (d : D.uses T V)
    (e : ∀ y, T.j.push y = y), N.atTriple K G G T V h = (D.common T V h d e).presentation

end DescentEndpoint

open DescentEndpoint

/-- Extend the partial choice simultaneously, retaining any comparisons
below a given cost that were already available. -/
def DescentEndpointIdentityStatement : Prop :=
  ∀ (M : Presentations.{u}) (D : CommonCharts.{u}), ∃ N : Presentations.{u},
    D.Realizes N ∧
    (∀ {K : Type} [Field K] [NumberField K] (G H : Pinned K)
      (T : Triple G H) (V : Finset (Place K)) (h : GoodPlaces T V),
      ¬ (D.uses T V ∧ Identity T) → N.atTriple K G H T V h = M.atTriple K G H T V h) ∧
    (NonstandardScalarIdentityStatement.{u} → ∀ n, M.Below n → N.Below n)

end Langlands.Stabilization.Descent
