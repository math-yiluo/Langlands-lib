import Langlands.GroupScheme.HomogeneousQuotientFromEmbedding
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Sites.CompatibleSheafification

/-! # The additive group structure on a commutative coset quotient -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothRelationQuotient

namespace Langlands.GroupScheme.CommutativeCosetQuotient

open HomogeneousQuotientFromEmbedding (arrowSpace source target relation_iff isEquivalenceRelation)

variable {S : Scheme.{u}} {G H : GroupScheme S} [IsCommMonObj G.X] (i : H ⟶ G)

private abbrev cosets (T : Over S) := (T ⟶ G.X) ⧸ (SubgroupFunctor.range i).carrier T

private def restrictCosets {T V : Over S} (a : V ⟶ T) : cosets i T →* cosets i V :=
  QuotientGroup.map _ _
    { toFun := fun x => a ≫ x
      map_one' := MonObj.comp_one a
      map_mul' := MonObj.comp_mul a } fun _ hx => (SubgroupFunctor.range i).comp_mem a hx

@[simp]
private theorem restrictCosets_mk {T V : Over S} (a : V ⟶ T) (x : T ⟶ G.X) :
    restrictCosets i a (QuotientGroup.mk x) = QuotientGroup.mk (a ≫ x) := rfl

set_option maxRecDepth 1500 in
/-- The additive presheaf of coset groups on all scheme tests. -/
def pointPresheaf : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj T := AddCommGrpCat.of (Additive (ULift.{u + 1} (cosets i T.unop)))
  map a := AddCommGrpCat.ofHom
    (MulEquiv.ulift.symm.toMonoidHom.comp
      ((restrictCosets i a.unop).comp MulEquiv.ulift.toMonoidHom)).toAdditive
  map_id T := by
    ext x
    obtain ⟨x⟩ := x
    induction x using Quotient.ind with
    | _ x => change ULift.up (restrictCosets i (𝟙 T.unop) (QuotientGroup.mk x)) = _
             rw [restrictCosets_mk, Category.id_comp]
             rfl
  map_comp a b := by
    ext x
    obtain ⟨x⟩ := x
    induction x using Quotient.ind with
    | _ x => change ULift.up (restrictCosets i (b.unop ≫ a.unop) (QuotientGroup.mk x)) =
               ULift.up (restrictCosets i b.unop (restrictCosets i a.unop (QuotientGroup.mk x)))
             simp only [restrictCosets_mk, Category.assoc]

variable [Mono i.hom.hom]

private abbrev relationPointPresheaf : Presheaf S :=
  quotientPresheaf (arrowSpace i) (source i) (target i) (isEquivalenceRelation i)

private def pointEquiv (T : Over S) :
    Additive (ULift.{u + 1} (cosets i T)) ≃ (relationPointPresheaf i).obj (op T) where
  toFun q := Quotient.liftOn q.toMul.down (fun x => Quotient.mk _ ⟨x⟩) fun x y hxy =>
    Quotient.sound ((relation_iff i T x y).2 (QuotientGroup.leftRel_apply.mp hxy))
  invFun q := Quotient.liftOn q (fun x => Additive.ofMul (ULift.up (QuotientGroup.mk x.down)))
    fun x y hxy => by
      change Additive.ofMul (ULift.up (QuotientGroup.mk x.down : cosets i T)) =
        Additive.ofMul (ULift.up (QuotientGroup.mk y.down : cosets i T))
      have := (relation_iff i T x.down y.down).mp hxy
      exact congrArg (fun (z : cosets i T) => Additive.ofMul (ULift.up z))
        (Quotient.sound (QuotientGroup.leftRel_apply.mpr this))
  left_inv q := by
    obtain ⟨q⟩ := q
    induction q using Quotient.ind
    rfl
  right_inv q := by
    induction q using Quotient.ind
    rfl

/-- The underlying classes of the group presheaf are the classes of the coset relation. -/
def pointPresheafIso : pointPresheaf i ⋙ forget AddCommGrpCat.{u + 1} ≅ relationPointPresheaf i :=
  NatIso.ofComponents (fun T => (pointEquiv i T.unop).toIso) (by
    intro T V a
    ext x
    change Additive (ULift.{u + 1} (cosets i T.unop)) at x
    obtain ⟨x⟩ := x
    induction x using Quotient.ind
    rfl)

/-- Étale sheafification of the ordinary coset groups. -/
def groupSheaf : Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1} :=
  (presheafToSheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u + 1}).obj (pointPresheaf i)

/-- The underlying presheaf of the sheaf of groups is the canonical quotient. -/
def groupSheafIso :
    (groupSheaf i).obj ⋙ forget AddCommGrpCat.{u + 1} ≅
      (quotientSheaf (arrowSpace i) (source i) (target i) (isEquivalenceRelation i)).obj := by
  let J := Scheme.etaleTopology.over S
  exact Functor.isoWhiskerRight
      (plusPlusIsoSheafify J AddCommGrpCat.{u + 1} (pointPresheaf i)).symm
        (forget AddCommGrpCat.{u + 1}) ≪≫
    J.sheafifyCompIso (forget AddCommGrpCat.{u + 1}) (pointPresheaf i) ≪≫
    plusPlusIsoSheafify J (Type (u + 1)) (pointPresheaf i ⋙ forget AddCommGrpCat.{u + 1}) ≪≫
    (sheafToPresheaf J (Type (u + 1))).mapIso
      ((presheafToSheaf J (Type (u + 1))).mapIso (pointPresheafIso i))

end Langlands.GroupScheme.CommutativeCosetQuotient
