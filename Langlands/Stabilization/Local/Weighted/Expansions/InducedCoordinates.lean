import Langlands.Stabilization.Local.Weighted.Expansions.EllipticRestriction

/-! # Block decompositions from equivariant coordinates -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

namespace EllipticRestriction

/-- Coordinates on an induced space. The last field expresses permutation
by a vanishing test, without choosing maps between different factors. -/
structure Coordinates {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (U : V ≃ₗ[ℂ] V) where
  I : Type u
  [finite : Fintype I]
  W : I → Type v
  [add : ∀ j, AddCommGroup (W j)]
  [mod : ∀ j, Module ℂ (W j)]
  rep : ∀ j, Representation ℂ G (W j)
  adm : ∀ j, IsAdmissible (rep j)
  E : V ≃ₗ[ℂ] (∀ j, W j)
  equivariant : ∀ g v j, E (π g v) j = rep j g (E v j)
  perm : Equiv.Perm I
  moves : ∀ j v, E v j = 0 → E (U v) (perm j) = 0

attribute [instance] Coordinates.finite Coordinates.add Coordinates.mod

/-- A coordinate of a twisted action realizes a specified model. -/
def Coordinates.Realizes {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ G V} {U : V ≃ₗ[ℂ] V} (C : Coordinates π U)
    (j : C.I) {θ : G ≃* G} (X : Model.{u,v} G θ) : Prop :=
  ∃ e : (C.rep j).Equiv X.J.representation,
    ∀ v, e (C.E (U v) j) = X.op (e (C.E v j))

end EllipticRestriction

open EllipticRestriction

/-- Construct the blocks of (6),(7) and the copies of (4) from
equivariant function coordinates with the indicated operator laws. -/
def InducedCoordinatesStatement : Prop :=
  (∀ {G : Type u} [Group G] [TopologicalSpace G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (U : V ≃ₗ[ℂ] V) (C : Coordinates π U),
    ∃ B : TwistBlocks.{u,v,v,u} π U, ∃ e : B.I ≃ C.I,
      (∀ j, e (B.perm j) = C.perm (e j)) ∧
      ∀ j {θ : G ≃* G} (X : Model.{u,v} G θ), C.Realizes (e j) X → Identifies B j X) ∧
  ∀ {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    {θ : G ≃* G} (A : TwistExtension θ H D)
    (Y : Model.{u,v} H (.refl H)) (X : Model.{u,v} G θ)
    {I : Type u} [Fintype I] (E : Y.J ≃ₗ[ℂ] (I → X.J)),
    (∀ g v j, E (Y.J.representation (A.i g) v) j = X.J.representation g (E v j)) →
    (∀ v j, E (Y.J.representation A.t (Y.op v)) j = X.op (E v j)) →
    Copies A Y X (Fintype.card I)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InducedCoordinatesStatement
