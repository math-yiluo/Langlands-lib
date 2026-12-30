import Langlands.Ngo.Hitchin.CharacteristicCondition
import Langlands.Ngo.Hitchin.RigidifiedRepresentation
import Langlands.AlgebraicGeometry.Stacks.BaseChange

/-! # The stack of Higgs pairs over a prescribed parameter -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.CategoryTheory.StackPullback
open Langlands.AlgebraicGeometry.Stacks
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (a : Parameter X C A) {G : GroupScheme X.left} {V : Over X.left} [ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ)

theorem testParameter_natural {T U : Over A.left} (f : U ⟶ T) :
    (Over.pullback X.hom).map ((Over.map A.hom).map f) ≫ testParameter X a T =
      testParameter X a U := by
  unfold testParameter
  rw [← Category.assoc, ← Functor.map_comp, testProjection_natural]

/-- The characteristic of the underlying pair equals the restriction of `a`. -/
def characteristicCondition :
    FamilyCondition (reindex (Over.map A.hom) (higgsStack X G V)) where
  holds T M := characteristicParameter X χ h
    ((higgsStackEquivalence X G V ((Over.map A.hom).obj T.unop)).inverse.obj M) =
      testParameter X a T.unop
  restrict {T U} f {M} hm := by
    let P := (higgsStackEquivalence X G V ((Over.map A.hom).obj T.unop)).inverse.obj M
    exact (characteristicParameter_restrict X χ h ((Over.map A.hom).map f.unop) P).trans
      ((congrArg ((Over.pullback X.hom).map ((Over.map A.hom).map f.unop) ≫ ·) hm).trans
        (testParameter_natural X a f.unop))

/-- The Hitchin fibre over `a`, evaluated on schemes over the parameter scheme. -/
abbrev higgsFiberStack : LocallyDiscrete (Over A.left)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1} :=
  (characteristicCondition X a χ h).diagram

instance higgsFiberStack_isGroupoid (T : LocallyDiscrete (Over A.left)ᵒᵖ) :
    IsGroupoid ((higgsFiberStack X a χ h).obj T) := by
  let : IsGroupoid ((reindex (Over.map A.hom) (higgsStack X G V)).obj T) :=
    higgsStack_isGroupoid X G V (.mk (op ((Over.map A.hom).obj T.as.unop)))
  exact FamilyCondition.groupoid _ _

/-- The inclusion of pairs in the fibre into all pairs over the parameter scheme. -/
abbrev higgsFiberInclusion : Pseudofunctor.StrongTrans (higgsFiberStack X a χ h)
    (reindex (Over.map A.hom) (higgsStack X G V)) :=
  (characteristicCondition X a χ h).inclusion

/-- Equality of parameters on a covering sieve of tests detects equality globally. -/
theorem parameter_ext_of_sieve {T : Over A.left} (R : Sieve T)
    (hR : R ∈ Scheme.fppfTopology.over A.left T)
    {b c : Parameter X C ((Over.map A.hom).obj T)}
    (he : ∀ {U : Over A.left} (f : U ⟶ T), R f →
      (Over.pullback X.hom).map ((Over.map A.hom).map f) ≫ b =
        (Over.pullback X.hom).map ((Over.map A.hom).map f) ≫ c) : b = c := by
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp
    (((Scheme.fppfTopology.overMapPullback (Type (u+1)) A.hom).obj
      (baseSheaf X C)).property)
  apply (parameterEquiv X C _).symm.injective
  apply (hs R hR).isSeparatedFor.ext
  intro U f hf
  exact congrArg (parameterEquiv X C _).symm (he f hf)

/-- Fppf descent of the groupoids with fixed characteristic. -/
theorem higgsFiberStack_isStack [IsAffineHom G.X.hom] :
    (higgsFiberStack X a χ h).IsStack (Scheme.fppfTopology.over A.left) := by
  have hs : IsGroupoidStack (higgsStack X G V) :=
    ⟨fun T => higgsStack_isGroupoid X G V (.mk (op T)), higgsStack_isStack X G V⟩
  let := (hs.baseChange A.hom).descent
  apply (characteristicCondition X a χ h).isStack
  · intro T R hR M hm
    apply parameter_ext_of_sieve X R hR
    intro U f hf
    rw [testParameter_natural, ← characteristicParameter_restrict X χ h]
    exact hm f hf
  · intro T M N e hn
    exact (characteristicParameter_eq X χ h
      ((higgsStackEquivalence X G V ((Over.map A.hom).obj T.unop)).inverse.map e.hom)).trans hn

theorem higgsFiberStack_isGroupoidStack [IsAffineHom G.X.hom] :
    IsGroupoidStack (higgsFiberStack X a χ h) :=
  ⟨fun T => higgsFiberStack_isGroupoid X a χ h (.mk (op T)), higgsFiberStack_isStack X a χ h⟩

private def restrictEquivalence {D E : Type*} [Category* D] [Category* E] (e : D ≌ E)
    (p : D → Prop) (q : E → Prop)
    (hp : ∀ M, p M → q (e.functor.obj M)) (hq : ∀ N, q N → p (e.inverse.obj N)) :
    InducedCategory D (fun M : Subtype p => M.val) ≌
      InducedCategory E (fun N : Subtype q => N.val) :=
  CategoryTheory.Equivalence.mk
    { obj M := ⟨e.functor.obj M.val, hp _ M.property⟩
      map f := InducedCategory.homMk (e.functor.map f.hom)
      map_id M := InducedCategory.hom_ext (e.functor.map_id M.val)
      map_comp f g := InducedCategory.hom_ext (e.functor.map_comp f.hom g.hom) }
    { obj N := ⟨e.inverse.obj N.val, hq _ N.property⟩
      map f := InducedCategory.homMk (e.inverse.map f.hom)
      map_id N := InducedCategory.hom_ext (e.inverse.map_id N.val)
      map_comp f g := InducedCategory.hom_ext (e.inverse.map_comp f.hom g.hom) }
    (NatIso.ofComponents (fun M => InducedCategory.isoMk (e.unitIso.app M.val))
      (fun f => InducedCategory.hom_ext (e.unitIso.hom.naturality f.hom)))
    (NatIso.ofComponents (fun N => InducedCategory.isoMk (e.counitIso.app N.val))
      (fun f => InducedCategory.hom_ext (e.counitIso.hom.naturality f.hom)))

private def conditionEquivalence {K D : Type*} [Category* K] [Category* D]
    {F : LocallyDiscrete Kᵒᵖ ⥤ᵖ Cat} (P : FamilyCondition F) (T : Kᵒᵖ)
    (e : D ≌ F.obj (.mk T)) (p : D → Prop)
    (hp : ∀ M, p M → P.holds T (e.functor.obj M))
    (hq : ∀ N, P.holds T N → p (e.inverse.obj N)) :
    InducedCategory D (fun M : Subtype p => M.val) ≌ P.diagram.obj (.mk T) :=
  restrictEquivalence e p (P.holds T) hp hq

/-- At each test, recover the original groupoid of pairs of the prescribed characteristic. -/
def higgsFiberStackEquivalence (T : Over A.left) :
    HiggsFiber X (testParameter X a T) χ h ≌ (higgsFiberStack X a χ h).obj (.mk (op T)) := by
  refine conditionEquivalence (characteristicCondition X a χ h) (op T)
    (D := Higgs X G V ((Over.map A.hom).obj T))
    (higgsStackEquivalence X G V ((Over.map A.hom).obj T))
    (fun M => characteristicParameter X χ h M = testParameter X a T) ?_ ?_
  · exact fun _ hm => hm
  · exact fun _ hn => hn

end Langlands.Ngo.Hitchin
