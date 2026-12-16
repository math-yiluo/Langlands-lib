import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.Algebra.Category.Grp.LargeColimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.ConcreteSheafification

/-!
# Étale sheaves of quotients by varying relations

The sheafification step in Ngô §§5.5.2–4. On an étale object take
the quotient by the relations valid at every point of that object.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace Langlands.AlgebraicGeometry.EtaleRelationQuotient

variable {X : Scheme.{u}} {M : Type u} [AddCommGroup M]

/-- Relations common to every point of the étale object. -/
def common (N : X → AddSubgroup M) (U : X.Etale) : AddSubgroup M :=
  ⨅ y : U.left, N (U.hom y)

theorem common_le (N : X → AddSubgroup M) {U V : X.Etale} (f : V ⟶ U) :
    common N U ≤ common N V := by
  apply le_iInf
  intro y
  have h := iInf_le (fun z : U.left => N (U.hom z)) (f.left y)
  have w : f.left ≫ U.hom = V.hom := MorphismProperty.Over.w f
  rw [← Scheme.Hom.comp_apply, w] at h
  exact h

/-- Transition by the identity on representatives. -/
def transition {A B : AddSubgroup M} (h : A ≤ B) :
    AddCommGrpCat.of (M ⧸ A) ⟶ AddCommGrpCat.of (M ⧸ B) :=
  AddCommGrpCat.ofHom (QuotientAddGroup.map A B (AddMonoidHom.id M) h)

/-- The presheaf of classes of single constant representatives. -/
def presheaf (N : X → AddSubgroup M) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (M ⧸ common N U.unop)
  map f := transition (common_le N f.unop)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro m
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective (common N U.unop) m
    rfl
  map_comp {U V W} f g := by
    apply ConcreteCategory.hom_ext
    intro m
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective (common N U.unop) m
    rfl

/-- The projection on the presheaf of single representatives. -/
def project (N : X → AddSubgroup M) :
    (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of M) ⟶ presheaf N where
  app U := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (common N U.unop))
  naturality _ _ _ := by rfl

/-- Allow representatives that exist only locally for the étale topology. -/
def sheaf (N : X → AddSubgroup M) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (presheafToSheaf X.smallEtaleTopology _).obj (presheaf N)

/-- Projection from the constant sheaf. -/
def projection (N : X → AddSubgroup M) :
    (constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ sheaf N :=
  (presheafToSheaf X.smallEtaleTopology _).map (project N)

/-- Locus of validity of each relation is open. -/
def OpenRelations (N : X → AddSubgroup M) : Prop :=
  ∀ m : M, IsOpen {x | m ∈ N x}

/-- Evaluate a map out of the constant sheaf on the germ of a constant
representative at a geometric point. -/
def germ {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (q : (constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ F)
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ X)
    (U : X.Etale) (t : (Scheme.pointSmallEtale s).fiber.obj U) :
    AddCommGrpCat.of M ⟶ (Scheme.pointSmallEtale s).sheafFiber.obj F :=
  (toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of M))).app (op U) ≫
    q.hom.app (op U) ≫ (Scheme.pointSmallEtale s).toPresheafFiber U t F.obj

/-- The given map presents the required quotient at every geometric stalk. -/
def Presents (N : X → AddSubgroup M) {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (q : (constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ F) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ X)
    (U : X.Etale) (t : (Scheme.pointSmallEtale s).fiber.obj U),
    Function.Surjective (germ q s U t) ∧
      (germ q s U t).hom.ker = N (s (IsLocalRing.closedPoint K))

end Langlands.AlgebraicGeometry.EtaleRelationQuotient

namespace Langlands.AlgebraicGeometry

open EtaleRelationQuotient

/-- Open relations give precisely the prescribed geometric stalks. The
resulting quotient is characterized by the geometric presentation and
is functorial for enlargement of the relations. -/
def EtaleRelationQuotientStatement : Prop :=
  ∀ (X : Scheme.{u}) (M : Type u) [AddCommGroup M] (N : X → AddSubgroup M),
    OpenRelations N →
    Epi (projection N) ∧ Presents N (projection N) ∧
    (∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
      (q : (constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ F),
      Presents N q → Epi q ∧ ∃! i : sheaf N ≅ F, projection N ≫ i.hom = q) ∧
    ∀ N' : X → AddSubgroup M, OpenRelations N' → N ≤ N' →
      ∃! f : sheaf N ⟶ sheaf N', Epi f ∧ projection N ≫ f = projection N'

end Langlands.AlgebraicGeometry
