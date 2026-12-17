import Langlands.GroupScheme.TorsorQuotientPatch
import Langlands.GroupScheme.TorsorQuotientRestriction
import Mathlib.CategoryTheory.Comma.Basic

/-! # Patch groupoids as comma categories of restriction functors -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} (G : GroupScheme S) (Z : Over S) [ModObj G.X Z]
  {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D)

/-- Regard a patch as its two torsors and the overlap arrow between restrictions. -/
def Patch.toComma : Patch G i j ⥤ Comma (reindex G i) (reindex G j) where
  obj A := ⟨A.P, A.Q, A.e⟩
  map v := ⟨v.f, v.g, v.comm⟩

instance Patch.toComma_isEquivalence : (Patch.toComma G i j).IsEquivalence where
  faithful := ⟨fun h => Hom.ext (congrArg CommaMorphism.left h) (congrArg CommaMorphism.right h)⟩
  full := ⟨fun a => ⟨⟨a.left, a.right, a.w⟩, rfl⟩⟩
  essSurj := ⟨fun A => ⟨⟨A.left, A.right, A.hom⟩, ⟨Iso.refl A⟩⟩⟩

namespace SectionPatch

attribute [local instance] TwistBaseChange.action

/-- Matching of the sections is exactly the condition that the overlap
arrow is a morphism in the quotient fibre. -/
def commaObj (B : SectionPatch G Z i j) :
    Comma (QuotientObject.reindex G Z i) (QuotientObject.reindex G Z j) where
  left := ⟨B.A.P, B.s.a⟩
  right := ⟨B.A.Q, B.s.b⟩
  hom := QuotientObject.homMk G Z B.A.e (by
    exact (congrArg (B.A.e.iso.hom.left ≫ ·)
      (QuotientObject.restrict_fst G Z j ⟨B.A.Q, B.s.b⟩)).trans
      (B.s.comm.trans (QuotientObject.restrict_fst G Z i ⟨B.A.P, B.s.a⟩).symm))

/-- Recover the patch of torsors and its matching sections. -/
def ofCommaObj (C : Comma (QuotientObject.reindex G Z i) (QuotientObject.reindex G Z j)) :
    SectionPatch G Z i j where
  A := ⟨C.left.P, C.right.P, C.hom.e⟩
  s := ⟨C.left.a, C.right.a, by
    have h := congrArg (· ≫ Limits.pullback.fst Z.hom K.hom)
      (QuotientObject.comm_left G Z C.hom)
    change (C.hom.e.iso.hom.left ≫ (QuotientObject.restrict G Z j C.right).a.hom.left) ≫ _ =
      (QuotientObject.restrict G Z i C.left).a.hom.left ≫ _ at h
    rw [Category.assoc, QuotientObject.restrict_fst, QuotientObject.restrict_fst] at h
    exact h⟩

/-- Express a patch of pairs as an object of the comma category of the
two restrictions of quotient groupoids. -/
def toComma : SectionPatch G Z i j ⥤
    Comma (QuotientObject.reindex G Z i) (QuotientObject.reindex G Z j) where
  obj := commaObj G Z i j
  map {B C} v := {
    left := ⟨v.e.f, congrArg (fun s => s.a.hom) v.comm⟩
    right := ⟨v.e.g, congrArg (fun s => s.b.hom) v.comm⟩
    w := QuotientObject.Hom.ext v.e.comm }

instance toComma_isEquivalence : (toComma G Z i j).IsEquivalence where
  faithful := by
    constructor
    intro B C v w h
    exact Hom.ext (Patch.Hom.ext (congrArg (fun a => a.left.e) h)
      (congrArg (fun a => a.right.e) h))
  full := by
    constructor
    intro B C a
    refine ⟨⟨⟨a.left.e, a.right.e, congrArg (fun v => v.e) a.w⟩, ?_⟩, rfl⟩
    exact Patch.Section.ext (QuotientObject.precomp_eq a.left) (QuotientObject.precomp_eq a.right)
  essSurj := ⟨fun C => ⟨ofCommaObj G Z i j C, ⟨Iso.refl C⟩⟩⟩

end SectionPatch

end Langlands.GroupScheme.FppfTorsor
