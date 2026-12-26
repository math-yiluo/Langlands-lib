import Langlands.Ngo.Hitchin.FramingProjection
import Langlands.Ngo.Hitchin.PicardModificationProof
import Langlands.Ngo.Hitchin.PicardKernelMapsProof
import Langlands.GroupScheme.TorsorProductPullback

/-! # Compatibility of the two pullbacks used for framed and unframed classes -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Ngo.Hitchin.Framing

section
variable {S : Scheme.{u}} (G : GroupScheme S) {A B C : Over S}

private theorem reindex_equiv (e : A ≅ B) : (reindex G e.hom).IsEquivalence := by
  refine Functor.IsEquivalence.mk' (reindex G e.inv) ?_ ?_
  · exact ((reindexComp G e.inv e.hom) ≪≫
      eqToIso (congrArg (reindex G) e.inv_hom_id) ≪≫ reindexId G B).symm
  · exact (reindexComp G e.hom e.inv) ≪≫
      eqToIso (congrArg (reindex G) e.hom_inv_id) ≪≫ reindexId G A

@[reassoc] private lemma map_fst {U V : GroupScheme B.left} (f : A ⟶ B) (a : U ⟶ V) :
    ((baseChange f.left).map a).hom.hom.left ≫ Limits.pullback.fst V.X.hom f.left =
      Limits.pullback.fst U.X.hom f.left ≫ a.hom.hom.left :=
  Limits.pullback.lift_fst _ _ _

private abbrev overMap (f : A ⟶ B) (g : B ⟶ C) (d : A ⟶ C) (h : f ≫ g = d) :
    Over.mk d.left ⟶ Over.mk g.left :=
  Over.homMk f.left (congrArg Over.Hom.left h)

private theorem compare_groups (f : A ⟶ B) (g : B ⟶ C) (d : A ⟶ C) (h : f ≫ g = d) :
    (baseChange f.left).mapIso (groupComparison G g) ≪≫ groupComparison G f =
      groupComparison ((baseChange C.hom).obj G) (overMap f g d h) ≪≫ groupComparison G d := by
  subst d
  apply Iso.ext
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · simp only [groupComparison, Iso.trans_hom, Functor.mapIso_hom, Grp.comp_hom_hom,
      Over.comp_left, Category.assoc, Descent.pullbackComparison_hom_fst]
    rw [map_fst_assoc f, Descent.pullbackComparison_hom_fst]
    exact (Descent.pullbackComparison_hom_fst_assoc g.left f.left (f.left ≫ g.left)
      rfl ((baseChange C.hom).obj G) (Limits.pullback.fst G.X.hom C.hom)).symm
  · exact (Over.w _).trans (Over.w _).symm

private def compare_torsors (f : A ⟶ B) (g : B ⟶ C) (d : A ⟶ C) (h : f ≫ g = d)
    (P : FppfTorsor.Fiber ((baseChange C.hom).obj G) (Over.mk g.left)) :
    (reindex G f).obj (P.changeGroup (groupComparison G g)) ≅
      ((reindex ((baseChange C.hom).obj G) (overMap f g d h)).obj P).changeGroup
        (groupComparison G d) := by
  refine (changeGroupFunctor (groupComparison G f)).mapIso
    ((changeGroupPullbackIso (groupComparison G g) f.left).app P) ≪≫ ?_
  refine (Groupoid.isoEquivHom _ _).symm ((P.pullback f.left).changeGroupTrans
    ((baseChange f.left).mapIso (groupComparison G g)) (groupComparison G f)) ≪≫ ?_
  rw [compare_groups G f g d h]
  exact ((Groupoid.isoEquivHom _ _).symm ((P.pullback f.left).changeGroupTrans
    (groupComparison ((baseChange C.hom).obj G) (overMap f g d h)) (groupComparison G d))).symm

end

variable {k Ω : Type u} [Field k] [Field Ω] (X : Over (Spec (.of k))) {C : Over X.left}
  (J₀ : CommGroupScheme C.left) {t : Spec (.of Ω) ⟶ Spec (.of k)}
  (p : Parameter X C (Over.mk t)) {T V : Over (Spec (.of Ω))}

local notation "Y" => Over.mk (projection X (Over.mk t))
local notation "J" => CommGroupScheme.toGrp (centralizer X J₀ p)

abbrev curveIso (T : Over (Spec (.of Ω))) :
    Over.mk (testCurveMap X p T).left ≅ family Y T :=
  Over.isoMk (family_isPullback X (testProjection (Over.mk t) T)).flip.isoPullback
    (family_isPullback X (testProjection (Over.mk t) T)).flip.isoPullback_hom_snd

theorem onFramedTest_equiv (T : Over (Spec (.of Ω))) :
    (onFramedTest X J₀ p T).IsEquivalence := by
  have := reindex_equiv J (curveIso X p T)
  exact ((reindex J (curveIso X p T).hom).asEquivalence.trans
    (changeGroupEquivalence (groupComparison J₀.toGrp (testCurveMap X p T)))).isEquivalence_functor

private lemma curveIso_natural (f : V ⟶ T) :
    overMap ((parameterTests X p).map f) (testCurveMap X p T) (testCurveMap X p V)
      (testCurveMap_natural X p f) ≫ (curveIso X p T).hom =
      (curveIso X p V).hom ≫ (Over.pullback (Y).hom).map f := by
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · let e := (family_isPullback X (testProjection (Over.mk t) T)).flip
    let d := (family_isPullback X (testProjection (Over.mk t) V)).flip
    simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, Limits.pullback.lift_fst]
    rw [show (curveIso X p T).hom.left ≫ Limits.pullback.fst T.hom (Y).hom = _
      from e.isoPullback_hom_fst, ← Category.assoc (curveIso X p V).hom.left,
      show (curveIso X p V).hom.left ≫ Limits.pullback.fst V.hom (Y).hom = _
      from d.isoPullback_hom_fst]
    exact (family_isPullback X ((Over.map (Over.mk t).hom).map f)).w
  · exact (Over.w _).trans (Over.w _).symm

/-- Changing the test scheme in either description gives isomorphic bundles. -/
def restrictIso (f : V ⟶ T) (P : Bun Y J T) :
    (reindex J₀.toGrp ((parameterTests X p).map f)).obj ((onFramedTest X J₀ p T).obj P) ≅
      (onFramedTest X J₀ p V).obj ((Bun.restrict Y J f).obj P) := by
  let b := (parameterTests X p).map f
  let h := testCurveMap_natural X p f
  let u := overMap b (testCurveMap X p T) (testCurveMap X p V) h
  refine compare_torsors J₀.toGrp b _ _ h ((reindex J (curveIso X p T).hom).obj P) ≪≫ ?_
  refine (changeGroupFunctor (groupComparison J₀.toGrp (testCurveMap X p V))).mapIso ?_
  exact (reindexComp J u (curveIso X p T).hom).app P ≪≫
    eqToIso (congrArg (fun a => (reindex J a).obj P) (curveIso_natural X p f)) ≪≫
    ((reindexComp J (curveIso X p V).hom ((Over.pullback (Y).hom).map f)).app P).symm

/-- Contracted products can be transported through the comparison. -/
def product {P Q : Bun Y J T} (D : ContractedProduct P Q) :
    ContractedProduct ((onFramedTest X J₀ p T).obj P) ((onFramedTest X J₀ p T).obj Q) :=
  ((D.pullback (curveIso X p T).hom.left).changeGroup
    (groupComparison J (curveIso X p T).hom)).changeGroup
      (groupComparison J₀.toGrp (testCurveMap X p T))

end Langlands.Ngo.Hitchin.Framing
