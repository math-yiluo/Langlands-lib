import Langlands.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.CategoryTheory.Sites.Over

/-! # Families of sections and the Hitchin base

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.2.3 and §4.5,
printed pp. 57–58 and 60. The scheme `C` over `X` specializes to `c_D`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B)

/-- The family over a test scheme, viewed over the curve via the second projection. -/
abbrev family (S : Over B) : Over X.left := (Over.pullback X.hom).obj S

/-- A parameter over `S` is a map `S ×_B X → C` over `X`. -/
abbrev Parameter (C : Over X.left) (S : Over B) := family X S ⟶ C

/-- The Hitchin base as a presheaf, using lifted points as for algebraic spaces. -/
abbrev base (C : Over X.left) : Presheaf B :=
  (Over.pullback X.hom).op ⋙ (schemeYoneda X.left).obj C

/-- This presheaf carries fppf descent by continuity of pullback on the slice sites. -/
def baseSheaf (C : Over X.left) : FppfSheaf B :=
  ((Over.pullback X.hom).sheafPushforwardContinuous (Type (u + 1))
    (fppfTopology B) (fppfTopology X.left)).obj ((schemeSheaf X.left).obj C)

variable {C C' : Over X.left} {S S' : Over B}

theorem baseSheaf_obj (C : Over X.left) : (baseSheaf X C).obj = base X C := rfl

/-- Remove the universe lift on points. -/
def parameterEquiv (C : Over X.left) (S : Over B) :
    (base X C).obj (op S) ≃ Parameter X C S := Equiv.ulift

theorem parameterEquiv_map (f : S' ⟶ S) (a : (base X C).obj (op S)) :
    parameterEquiv X C S' ((base X C).map f.op a) =
      (Over.pullback X.hom).map f ≫ parameterEquiv X C S a := rfl

/-- A morphism of coefficient schemes induces a map of bases by composition. -/
def baseMap (ν : C ⟶ C') : base X C ⟶ base X C' :=
  Functor.whiskerLeft (Over.pullback X.hom).op ((schemeYoneda X.left).map ν)

theorem parameterEquiv_baseMap (ν : C ⟶ C') (a : (base X C).obj (op S)) :
    parameterEquiv X C' S ((baseMap X ν).app (op S) a) = parameterEquiv X C S a ≫ ν := rfl

variable {A : Over B}

/-- The evaluation morphism over a scheme presenting the entire functor of sections. -/
def evaluation (e : (schemeYoneda B).obj A ≅ base X C) : Parameter X C A :=
  parameterEquiv X C A (e.hom.app (op A) (ULift.up (𝟙 A)))

/-- Pulling back evaluation recovers the family classified by any map to the base. -/
theorem evaluation_natural (e : (schemeYoneda B).obj A ≅ base X C) (f : S ⟶ A) :
    (Over.pullback X.hom).map f ≫ evaluation X e =
      parameterEquiv X C S (e.hom.app (op S) (ULift.up f)) := by
  unfold evaluation
  rw [← parameterEquiv_map]
  refine (congrArg (parameterEquiv X C S)
    (types_congr_hom (e.hom.naturality f.op) (ULift.up (𝟙 A))).symm).trans ?_
  change parameterEquiv X C S (e.hom.app (op S) (ULift.up (f ≫ 𝟙 A))) = _
  rw [Category.comp_id]

/-- The classifying map of a family of sections under a representation of the base. -/
def classify (e : (schemeYoneda B).obj A ≅ base X C) (a : Parameter X C S) : S ⟶ A :=
  (e.inv.app (op S) (ULift.up a)).down

@[simp]
theorem evaluation_classify (e : (schemeYoneda B).obj A ≅ base X C) (a : Parameter X C S) :
    (Over.pullback X.hom).map (classify X e a) ≫ evaluation X e = a := by
  rw [evaluation_natural]
  unfold classify
  exact congrArg (parameterEquiv X C S) (types_congr_hom (e.inv_hom_id_app (op S)) (ULift.up a))

@[simp]
theorem classify_evaluation (e : (schemeYoneda B).obj A ≅ base X C) (f : S ⟶ A) :
    classify X e ((Over.pullback X.hom).map f ≫ evaluation X e) = f := by
  rw [evaluation_natural]
  change (e.inv.app (op S) (e.hom.app (op S) (ULift.up f))).down = f
  exact congrArg (fun z : ULift.{u + 1} (S ⟶ A) => z.down)
    (types_congr_hom (e.hom_inv_id_app (op S)) (ULift.up f))

end Langlands.Ngo.Hitchin
