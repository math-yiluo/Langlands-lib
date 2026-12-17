import Langlands.AlgebraicGeometry.EtaleFamilyComponents

/-!
# Comparing maps of étale component sheaves on labels

The map of the two component sheaves in Ngô §5.5 is specified on a
common group of labels. Its action on arbitrary sections is tested on
the geometric components of the representing families.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u v w

namespace Langlands.AlgebraicGeometry

open EtaleRelationQuotient

namespace EtaleFamilyComponents

variable {X : Scheme.{u}} {A : Geometric X → AddCommGrpCat.{v}}
  {B : Geometric X → AddCommGrpCat.{w}} {M : Type u} [AddCommGroup M]

/-- The data in `Realizes` with the geometric identifications exposed. -/
def Identifies (R : ∀ U, Set (Values A U)) (q : ∀ p, M →+ A p)
    (N : X → AddSubgroup M)
    (e : ∀ p : Geometric X, ((Scheme.pointSmallEtale p.s).sheafFiber.obj (sheaf N) :
      AddCommGrpCat) ≃+ A p) : Prop :=
  (∀ (p : Geometric X) (U : X.Etale) (t : (Scheme.pointSmallEtale p.s).fiber.obj U)
    (m : M), e p (germ (projection N) p.s U t m) = q p m) ∧
  ∀ U : X.Etale, Function.Injective (values e U) ∧ Set.range (values e U) = locally R U

/-- The geometric identifications carry the map of stalks and the map
on every section to the specified maps of geometric components. -/
def RealizesMap (R : ∀ U, Set (Values A U)) (S : ∀ U, Set (Values B U))
    (q : ∀ p, M →+ A p) (q' : ∀ p, M →+ B p) (i : ∀ p, A p →+ B p)
    {N N' : X → AddSubgroup M} (f : sheaf N ⟶ sheaf N') : Prop :=
  ∃ e e', Identifies R q N e ∧ Identifies S q' N' e' ∧
    (∀ (p : Geometric X)
      (a : ↑((Scheme.pointSmallEtale p.s).sheafFiber.obj (sheaf N) : AddCommGrpCat.{u})),
      e' p ((Scheme.pointSmallEtale p.s).sheafFiber.map f a) = i p (e p a)) ∧
    ∀ (U : X.Etale) (a : (sheaf N).obj.obj (op U)) (p : Geometric X)
      (t : (Scheme.pointSmallEtale p.s).fiber.obj U),
      values e' U (f.hom.app (op U) a) p t = i p (values e U a p t)

end EtaleFamilyComponents

open EtaleFamilyComponents

/-- Given compatible pointwise maps, the quotient morphism is the
unique map acting on geometric components as prescribed. -/
def EtaleFamilyComponentMapStatement : Prop :=
  ∀ (X : Scheme.{u}) (A : Geometric X → AddCommGrpCat.{v}) (B : Geometric X → AddCommGrpCat.{w})
    (R : ∀ U, Set (Values A U)) (S : ∀ U, Set (Values B U))
    (M : Type u) [AddCommGroup M] (q : ∀ p, M →+ A p) (q' : ∀ p, M →+ B p)
    (N N' : X → AddSubgroup M), OpenRelations N → OpenRelations N' → N ≤ N' →
    Realizes R q N → Realizes S q' N' →
    ∀ i : ∀ p, A p →+ B p, (∀ p m, i p (q p m) = q' p m) →
      (∃! f : sheaf N ⟶ sheaf N', RealizesMap R S q q' i f) ∧
      ∀ f : sheaf N ⟶ sheaf N', RealizesMap R S q q' i f ↔
        Epi f ∧ projection N ≫ f = projection N'

end Langlands.AlgebraicGeometry
