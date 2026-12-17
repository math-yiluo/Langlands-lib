import Langlands.AlgebraicGeometry.EtaleFamilyComponents
import Langlands.Geometry.EtalePullback

/-!
# Descent of component sheaves defined by families

When the geometric assignments defined locally by families are represented
on an étale cover, they define a sheaf on the base. Its restriction to
any such chart is characterized by evaluation at the geometric lifts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.Geometry.EtalePullback

universe u v

namespace Langlands.AlgebraicGeometry

namespace EtaleFamilyComponents

variable {X Y : Scheme.{u}} {A : Geometric X → AddCommGrpCat.{v}}

/-- The underlying geometric point on the base. -/
def Geometric.map (f : Y ⟶ X) (p : Geometric Y) : Geometric X :=
  { K := p.K, s := p.s ≫ f }

/-- Evaluate assignments over the base at the lifts from a chart. -/
def chartValues (f : Y ⟶ X) [Etale f] (V : Y.Etale)
    (a : Values A ((siteMap f).obj V)) : Values (A ∘ Geometric.map f) V :=
  fun p t => a (p.map f) ((Over.map f).map t)

/-- Additive identifications with the individual geometric groups. -/
abbrev StalkEquivs (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (A : Geometric X → AddCommGrpCat.{v}) :=
  ∀ p : Geometric X, ((Scheme.pointSmallEtale p.s).sheafFiber.obj F : AddCommGrpCat) ≃+ A p

/-- Sections are determined by their values and correspond to precisely the
assignments given étale locally by families. -/
def RepresentsFamilies (R : ∀ U, Set (Values A U))
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : StalkEquivs F A) : Prop :=
  ∀ U, Function.Injective (values e U) ∧ Set.range (values e U) = locally R U

/-- The analogous condition on a chart, using the families of the base
on the composite tests. -/
def RepresentsOn (R : ∀ U, Set (Values A U)) (f : Y ⟶ X) [Etale f]
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (d : StalkEquivs G (A ∘ Geometric.map f)) : Prop :=
  ∀ V, Function.Injective (values d V) ∧
    Set.range (values d V) = chartValues f V '' locally R ((siteMap f).obj V)

/-- The restriction isomorphism identifies the values on every geometric lift. -/
def RestrictionAgrees (f : Y ⟶ X) [Etale f]
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : StalkEquivs F A)
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (d : StalkEquivs G (A ∘ Geometric.map f))
    (i : (Langlands.Geometry.EtalePullback.restriction f _).obj F ≅ G) : Prop :=
  ∀ (V : Y.Etale) (s : F.obj.obj (op ((siteMap f).obj V))),
    values d V (i.hom.hom.app (op V) s) = chartValues f V (values e _ s)

end EtaleFamilyComponents

open EtaleFamilyComponents

/-- Étale descent from geometric component assignments, with a canonical
comparison on all charts carrying the same assignments. -/
def EtaleFamilyDescentStatement : Prop :=
  ∀ (X : Scheme.{u}) (A : Geometric X → AddCommGrpCat.{v})
    (R : ∀ U, Set (Values A U)), Stable R →
    (∀ x : X, ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_ : Etale f), x ∈ Set.range f ∧
      ∃ (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (d : StalkEquivs G (A ∘ Geometric.map f)),
        RepresentsOn R f d) →
    (∃ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (e : StalkEquivs F A),
      RepresentsFamilies R e) ∧
    ∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (e : StalkEquivs F A),
      RepresentsFamilies R e →
      ∀ (Y : Scheme.{u}) (f : Y ⟶ X) [Etale f]
        (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (d : StalkEquivs G (A ∘ Geometric.map f)),
        RepresentsOn R f d → ∃! i, RestrictionAgrees f e d i

end Langlands.AlgebraicGeometry
