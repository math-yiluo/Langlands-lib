import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

/-! # Multiplicativity of same-Levi families on a set of parabolics

Arthur's multiplicative property (2.3.9) asks `R_{Q''|Q} = R_{Q''|Q'} ∘ R_{Q'|Q}`
for the parabolic subgroups `Q, Q', Q''` in `P(M)`, the parabolics with Levi
component `M`. A `LeviParabolic M` is any closed semidirect decomposition
`P = M ⋉ N`, so `P(M)` is presented here as a set `S` of them. The file defines
multiplicativity on `S`; a chamber distance on `S` (the number of root
hyperplanes separating two chambers); the two local inputs of the reduction of
(2.3.9) to rank one, namely multiplicativity on triples where the distance is
additive and the inverse relation for adjacent parabolics; and the
normalization `r_{Q'|Q}⁻¹ J_{Q'|Q}` of a family by scalars (Arthur, (2.3.8)).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

section Distance

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- `d` behaves on `S` like the number of root hyperplanes separating two chambers
of a hyperplane arrangement: it vanishes exactly on the diagonal, is symmetric,
every pair at distance `k + 1` is joined through a neighbour of the first point
(distance `1`) at distance `k` from the second, and crossing to a neighbour
changes the distance from any point by exactly one. -/
structure ChamberDistance {M : Subgroup G} (S : Set (LeviParabolic M))
    (d : LeviParabolic M → LeviParabolic M → ℕ) : Prop where
  self_eq_zero : ∀ Q ∈ S, d Q Q = 0
  symm : ∀ Q ∈ S, ∀ Q' ∈ S, d Q Q' = d Q' Q
  eq_of_eq_zero : ∀ Q ∈ S, ∀ Q' ∈ S, d Q Q' = 0 → Q = Q'
  exists_adjacent : ∀ Q ∈ S, ∀ Q' ∈ S, ∀ k : ℕ, d Q Q' = k + 1 →
    ∃ Q₁ ∈ S, d Q Q₁ = 1 ∧ d Q₁ Q' = k
  adjacent : ∀ Q ∈ S, ∀ Q₁ ∈ S, ∀ Q₂ ∈ S, d Q₁ Q₂ = 1 →
    d Q Q₂ = d Q Q₁ + 1 ∨ d Q Q₁ = d Q Q₂ + 1

/-- The scalars `r Q Q' = r_{Q'|Q}` satisfy `r_{Q''|Q} = r_{Q''|Q'} r_{Q'|Q}` for
all `Q, Q', Q''` in `S` with `d Q Q'' = d Q Q' + d Q' Q''`. -/
def ScalarAdditiveOn {M : Subgroup G} (S : Set (LeviParabolic M))
    (d : LeviParabolic M → LeviParabolic M → ℕ) (r : LeviParabolic M → LeviParabolic M → ℂ) :
    Prop :=
  ∀ Q ∈ S, ∀ Q' ∈ S, ∀ Q'' ∈ S, d Q Q'' = d Q Q' + d Q' Q'' → r Q Q'' = r Q' Q'' * r Q Q'

end Distance

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Multiplicativity `R_{Q''|Q'} ∘ R_{Q'|Q} = R_{Q''|Q}` for all `Q, Q', Q''` in `S`
(Arthur, (2.3.9), with `S = P(M)`). -/
def SameLeviFamily.MultiplicativeOn {M : Subgroup G} {π : Representation ℂ M V}
    (S : Set (LeviParabolic M)) (R : SameLeviFamily M π) : Prop :=
  ∀ Q ∈ S, ∀ Q' ∈ S, ∀ Q'' ∈ S, (R Q' Q'').comp (R Q Q') = R Q Q''

/-- Multiplicativity `R_{Q''|Q'} ∘ R_{Q'|Q} = R_{Q''|Q}` for the `Q, Q', Q''` in `S`
with `d Q Q'' = d Q Q' + d Q' Q''`. -/
def SameLeviFamily.AdditiveOn {M : Subgroup G} {π : Representation ℂ M V}
    (S : Set (LeviParabolic M)) (d : LeviParabolic M → LeviParabolic M → ℕ)
    (R : SameLeviFamily M π) : Prop :=
  ∀ Q ∈ S, ∀ Q' ∈ S, ∀ Q'' ∈ S, d Q Q'' = d Q Q' + d Q' Q'' →
    (R Q' Q'').comp (R Q Q') = R Q Q''

/-- The inverse relation `R_{Q|Q'} ∘ R_{Q'|Q} = R_{Q|Q}` for `Q, Q'` in `S` at
distance one. -/
def SameLeviFamily.AdjacentInverseOn {M : Subgroup G} {π : Representation ℂ M V}
    (S : Set (LeviParabolic M)) (d : LeviParabolic M → LeviParabolic M → ℕ)
    (R : SameLeviFamily M π) : Prop :=
  ∀ Q ∈ S, ∀ Q' ∈ S, d Q Q' = 1 → (R Q' Q).comp (R Q Q') = R Q Q

/-- The relation `J_{Q|Q'} ∘ J_{Q'|Q} = r_{Q|Q'} r_{Q'|Q} J_{Q|Q}` for `Q, Q'` in `S`
at distance one, with `r Q Q' = r_{Q'|Q}`. -/
def SameLeviFamily.AdjacentPlancherelOn {M : Subgroup G} {π : Representation ℂ M V}
    (S : Set (LeviParabolic M)) (d : LeviParabolic M → LeviParabolic M → ℕ)
    (r : LeviParabolic M → LeviParabolic M → ℂ) (J : SameLeviFamily M π) : Prop :=
  ∀ Q ∈ S, ∀ Q' ∈ S, d Q Q' = 1 → (J Q' Q).comp (J Q Q') = (r Q' Q * r Q Q') • J Q Q

/-- The family `r_{Q'|Q}⁻¹ J_{Q'|Q}`, with `r Q Q' = r_{Q'|Q}` (Arthur, (2.3.8)). -/
def SameLeviFamily.normalize {M : Subgroup G} {π : Representation ℂ M V}
    (J : SameLeviFamily M π) (r : LeviParabolic M → LeviParabolic M → ℂ) :
    SameLeviFamily M π :=
  fun Q Q' => (r Q Q')⁻¹ • J Q Q'

end Langlands.Endoscopy.GenericIntertwining
