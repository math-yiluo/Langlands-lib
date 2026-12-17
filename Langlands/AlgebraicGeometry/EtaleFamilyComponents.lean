import Langlands.AlgebraicGeometry.EtaleRelationQuotient

/-!
# Étale sheaves of components defined by families

A geometric component assignment is a section if it is étale locally induced
by families. The comparison with a quotient of a constant sheaf uses the
local realizability of constant labels and openness of component equality.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u v

namespace Langlands.AlgebraicGeometry

open EtaleRelationQuotient

namespace EtaleFamilyComponents

/-- A geometric point, allowing any algebraically closed field in the base universe. -/
structure Geometric (X : Scheme.{u}) where
  K : Type u
  [field : Field K]
  [closed : IsAlgClosed K]
  s : Spec (CommRingCat.of K) ⟶ X

attribute [instance] Geometric.field Geometric.closed

variable {X : Scheme.{u}} (A : Geometric X → AddCommGrpCat.{v})
  {M : Type u} [AddCommGroup M]

/-- Values at all geometric points of an étale test, indexed by the underlying
geometric point of the base and its lift. -/
abbrev Values (U : X.Etale) :=
  ∀ p : Geometric X, (Scheme.pointSmallEtale p.s).fiber.obj U → A p

variable {A} {U V : X.Etale}

/-- Restrict an assignment by composing the lift with the test morphism. -/
def restrict (f : V ⟶ U) (a : Values A U) : Values A V :=
  fun p t => a p ((Scheme.pointSmallEtale p.s).fiber.map f t)

/-- The assignments realized by individual families persist on restriction. -/
def Stable (R : ∀ U, Set (Values A U)) : Prop :=
  ∀ ⦃U V : X.Etale⦄ (f : V ⟶ U) ⦃a⦄, a ∈ R U → restrict f a ∈ R V

/-- The locus where two families define the same geometric component is open
and equality depends only on the underlying point. -/
def OpenEquality (R : ∀ U, Set (Values A U)) : Prop :=
  ∀ (U : X.Etale) (a b : Values A U), a ∈ R U → b ∈ R U →
    ∃ W : U.left.Opens, ∀ (p : Geometric X) (t : (Scheme.pointSmallEtale p.s).fiber.obj U),
      a p t = b p t ↔ t.left (IsLocalRing.closedPoint p.K) ∈ W

/-- Values induced étale locally by actual families. Each lifted geometric
point has a neighborhood on which one family gives the entire assignment. -/
def locally (R : ∀ U, Set (Values A U)) (U : X.Etale) : Set (Values A U) :=
  {a | ∀ (p : Geometric X) (t : (Scheme.pointSmallEtale p.s).fiber.obj U),
    ∃ (V : X.Etale) (f : V ⟶ U) (z : (Scheme.pointSmallEtale p.s).fiber.obj V),
      (Scheme.pointSmallEtale p.s).fiber.map f z = t ∧ restrict f a ∈ R V}

/-- Assignment made by a fixed label. -/
def label (q : ∀ p, M →+ A p) (U : X.Etale) (m : M) : Values A U := fun p _ => q p m

/-- Read the germs of a section in the geometric component groups. -/
def values {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (e : ∀ p : Geometric X, ((Scheme.pointSmallEtale p.s).sheafFiber.obj F : AddCommGrpCat) ≃+
      A p) (U : X.Etale) : F.obj.obj (op U) →+ Values A U where
  toFun a p t := e p ((Scheme.pointSmallEtale p.s).toPresheafFiber U t F.obj a)
  map_zero' := by funext p t; simp; exact (e p).map_zero
  map_add' _ _ := by funext p t; simp; exact (e p).map_add _ _

/-- A quotient realizes the relative component sheaf if its stalks identify
with the geometric groups respecting the labels, and its sections identify
via germs with precisely the locally realizable assignments. -/
def Realizes (R : ∀ U, Set (Values A U)) (q : ∀ p, M →+ A p)
    (N : X → AddSubgroup M) : Prop :=
  ∃ e : ∀ p : Geometric X, ((Scheme.pointSmallEtale p.s).sheafFiber.obj (sheaf N) :
      AddCommGrpCat) ≃+ A p,
    (∀ (p : Geometric X) (U : X.Etale) (t : (Scheme.pointSmallEtale p.s).fiber.obj U)
      (m : M), e p (germ (projection N) p.s U t m) = q p m) ∧
    ∀ U : X.Etale, Function.Injective (values e U) ∧ Set.range (values e U) = locally R U

end EtaleFamilyComponents

open EtaleFamilyComponents

/-- A fibrewise presentation with open kernel relations gives a presentation
of the sheaf of components defined by families. -/
def EtaleFamilyComponentsStatement : Prop :=
  ∀ (X : Scheme.{u}) (A : Geometric X → AddCommGrpCat.{v})
    (R : ∀ U, Set (Values A U)), Stable R → OpenEquality R →
    ∀ (M : Type u) [AddCommGroup M] (q : ∀ p, M →+ A p) (N : X → AddSubgroup M),
    OpenRelations N →
    (∀ p, Function.Surjective (q p) ∧ (q p).ker = N (p.s (IsLocalRing.closedPoint p.K))) →
    (∀ (U : X.Etale) (m : M), label q U m ∈ locally R U) → Realizes R q N

end Langlands.AlgebraicGeometry
