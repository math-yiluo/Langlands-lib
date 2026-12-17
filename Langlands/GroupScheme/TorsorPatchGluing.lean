import Langlands.GroupScheme.TorsorSectionPatchBaseChange

/-! # Compatibility of gluing with a change of families -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Patch.BaseChange

section

variable {A B C D E : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Category* E]

private def compareRestriction (r : A ⥤ B) (s : C ⥤ D) (p : A ⥤ C) (f : B ⥤ E)
    (v : D ≌ E) (e : p ⋙ s ⋙ v.functor ≅ r ⋙ f) :
    p ⋙ s ≅ r ⋙ f ⋙ v.inverse :=
  Iso.isoCompInverse (H := v) (Functor.associator p s v.functor ≪≫ e) ≪≫
    Functor.associator r f v.inverse

private def compareGluing (r : A ≌ B) (s : C ≌ D) (p : A ⥤ C) (f : B ⥤ D)
    (e : p ⋙ s.functor ≅ r.functor ⋙ f) : r.inverse ⋙ p ≅ f ⋙ s.inverse :=
  Iso.isoCompInverse (H := s) (Functor.associator r.inverse p s.functor ≪≫
    Functor.isoWhiskerLeft r.inverse e ≪≫ r.invFunIdAssoc f)

end

variable {S T : Scheme.{u}} (G : GroupScheme S) (Z : Over S) [ModObj G.X Z] (b : T ⟶ S)
  {U D K : Over S} {i : K ⟶ U} {j : K ⟶ D} {U' D' K' : Over T}
  (i' : K' ⟶ U') (j' : K' ⟶ D')
  (r : Refinement i j ((Over.map b).map i') ((Over.map b).map j'))

/-- Pull back the two torsors and the overlap map along a morphism of spans
whose base morphism is `b`. -/
def pull : Patch G i j ⥤ Patch ((baseChange b).obj G) i' j' :=
  Refinement.pull G r ⋙ (view G b i' j').asEquivalence.inverse

/-- Pullback commutes with restriction to the patches. -/
def pullRestrictIso :
    pullbackFunctor G b ⋙ restrictPatch ((baseChange b).obj G) i' j' ≅
      restrictPatch G i j ⋙ pull G b i' j' r :=
  compareRestriction _ _ _ (Refinement.pull G r) (view G b i' j').asEquivalence
    (restrictIso G b i' j' ≪≫ (Refinement.restrictIso G r).symm)

/-- When both restriction functors are equivalences, pulling back a glued
torsor agrees naturally with gluing the pulled-back patch. -/
def glueIso [(restrictPatch G i j).IsEquivalence]
    [(restrictPatch ((baseChange b).obj G) i' j').IsEquivalence] :
    (restrictPatch G i j).asEquivalence.inverse ⋙ pullbackFunctor G b ≅
      pull G b i' j' r ⋙ (restrictPatch ((baseChange b).obj G) i' j').asEquivalence.inverse :=
  compareGluing (restrictPatch G i j).asEquivalence
    (restrictPatch ((baseChange b).obj G) i' j').asEquivalence _ _ (pullRestrictIso G b i' j' r)

attribute [local instance] TwistBaseChange.action

/-- Pullback of a patch with matching equivariant maps over a change of families. -/
def pullPairs : SectionPatch G Z i j ⥤
    SectionPatch ((baseChange b).obj G) ((Over.pullback b).obj Z) i' j' :=
  Refinement.pullPairs G Z r ⋙ (viewPairs G Z b i' j').asEquivalence.inverse

/-- Global pullback and patch restriction commute for pairs. -/
def pullRestrictPairsIso :
    QuotientObject.pullbackFunctor G Z b ⋙ QuotientObject.restrictPatch ((baseChange b).obj G)
      ((Over.pullback b).obj Z) i' j' ≅
    QuotientObject.restrictPatch G Z i j ⋙ pullPairs G Z b i' j' r :=
  compareRestriction _ _ _ (Refinement.pullPairs G Z r) (viewPairs G Z b i' j').asEquivalence
    (restrictPairsIso G Z b i' j' ≪≫ (Refinement.restrictPairsIso G Z r).symm)

/-- Pullback commutes with gluing pairs whenever both restriction functors
are equivalences. The comparison is natural in arrows of patches with sections. -/
def gluePairsIso [(QuotientObject.restrictPatch G Z i j).IsEquivalence]
    [(QuotientObject.restrictPatch ((baseChange b).obj G) ((Over.pullback b).obj Z) i' j').IsEquivalence] :
    (QuotientObject.restrictPatch G Z i j).asEquivalence.inverse ⋙
      QuotientObject.pullbackFunctor G Z b ≅
    pullPairs G Z b i' j' r ⋙ (QuotientObject.restrictPatch ((baseChange b).obj G)
      ((Over.pullback b).obj Z) i' j').asEquivalence.inverse :=
  compareGluing (QuotientObject.restrictPatch G Z i j).asEquivalence
    (QuotientObject.restrictPatch ((baseChange b).obj G) ((Over.pullback b).obj Z) i' j').asEquivalence
    _ _ (pullRestrictPairsIso G Z b i' j' r)

end Langlands.GroupScheme.FppfTorsor.Patch.BaseChange
