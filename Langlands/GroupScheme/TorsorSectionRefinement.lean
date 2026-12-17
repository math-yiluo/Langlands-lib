import Langlands.GroupScheme.TorsorPatchRefinement
import Langlands.GroupScheme.TorsorQuotientPatch
import Langlands.GroupScheme.TorsorQuotientRestriction

/-! # Changing the patch diagram for torsors with sections -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Patch.Refinement

attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} (G : GroupScheme S) (Z : Over S) [ModObj G.X Z]
  {U D K U' D' K' : Over S} {i : K ⟶ U} {j : K ⟶ D} {i' : K' ⟶ U'} {j' : K' ⟶ D'}

/-- Restrict one section, incorporating the comparison of its two target pullbacks. -/
def restrictLeg (u : U' ⟶ U) {P : Fiber G U}
    (a : P.EquivariantMap ((Over.pullback U.hom).obj Z)) :
    ((reindex G u).obj P).EquivariantMap ((Over.pullback U'.hom).obj Z) :=
  (QuotientObject.restrict G Z u ⟨P, a⟩).a

@[reassoc] lemma restrictLeg_fst (u : U' ⟶ U) {P : Fiber G U}
    (a : P.EquivariantMap ((Over.pullback U.hom).obj Z)) :
    (restrictLeg G Z u a).hom.left ≫ Limits.pullback.fst Z.hom U'.hom =
      projection G u P ≫ a.hom.left ≫ Limits.pullback.fst Z.hom U.hom :=
  QuotientObject.restrict_fst G Z u ⟨P, a⟩

lemma restrictLeg_precomp (u : U' ⟶ U) {P Q : Fiber G U}
    (a : Q.EquivariantMap ((Over.pullback U.hom).obj Z)) (f : P ⟶ Q) :
    (restrictLeg G Z u a).precomp ((reindex G u).map f) = restrictLeg G Z u (a.precomp f) := by
  let B : QuotientObject.Fiber G Z U := ⟨P, a.precomp f⟩
  let C : QuotientObject.Fiber G Z U := ⟨Q, a⟩
  let v : B ⟶ C := ⟨f, rfl⟩
  exact QuotientObject.precomp_eq ((QuotientObject.reindex G Z u).map v)

lemma restrictLeg_pullback (u : U' ⟶ U) {P : FppfTorsor G} (a : P.EquivariantMap Z) :
    (a.pullback U'.hom).precomp ((restrictComparison G u).hom.app P) =
      restrictLeg G Z u (a.pullback U.hom) := by
  apply EquivariantMap.ext
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · change (((restrictComparison G u).hom.app P).iso.hom.left ≫ (a.pullback U'.hom).hom.left) ≫
      Limits.pullback.fst Z.hom U'.hom = _
    rw [Category.assoc, EquivariantMap.pullback_fst, comparison_fst_assoc,
      restrictLeg_fst, EquivariantMap.pullback_fst]
  · exact (Over.w _).trans (Over.w _).symm

variable (r : Refinement i j i' j')

/-- The matching pair on the refined diagram. -/
def pullSection {A : Patch G i j} (s : A.Section Z) : ((pull G r).obj A).Section Z where
  a := restrictLeg G Z r.u s.a
  b := restrictLeg G Z r.d s.b
  comm := by
    rw [restrictLeg_fst, restrictLeg_fst]
    exact (pull_e_fst_assoc G r A (s.b.hom.left ≫ Limits.pullback.fst Z.hom D.hom)).trans
      ((congrArg (fun x => ((square G r.u r.k r.left).hom.app A.P).iso.hom.left ≫
          projection G r.k ((reindex G i).obj A.P) ≫ x) s.comm).trans
        (square_fst_assoc G r.u r.k r.left A.P
          (s.a.hom.left ≫ Limits.pullback.fst Z.hom U.hom)))

lemma pullSection_precomp {A B : Patch G i j} (s : B.Section Z) (v : A ⟶ B) :
    (pullSection G Z r s).precomp ((pull G r).map v) = pullSection G Z r (s.precomp v) :=
  Section.ext (restrictLeg_precomp G Z r.u s.a v.f) (restrictLeg_precomp G Z r.d s.b v.g)

/-- A map of spans induces a restriction on patches with sections. -/
def pullPairs : SectionPatch G Z i j ⥤ SectionPatch G Z i' j' where
  obj B := ⟨(pull G r).obj B.A, pullSection G Z r B.s⟩
  map {_ C} v := ⟨(pull G r).map v.e,
    (pullSection_precomp G Z r C.s v.e).trans (congrArg (pullSection G Z r) v.comm)⟩
  map_id B := SectionPatch.Hom.ext ((pull G r).map_id B.A)
  map_comp v w := SectionPatch.Hom.ext ((pull G r).map_comp v.e w.e)

/-- The canonical comparison for global torsors preserves both sections. -/
def restrictPairsHom (B : QuotientObject G Z) :
    (pullPairs G Z r).obj ((QuotientObject.restrictPatch G Z i j).obj B) ⟶
      (QuotientObject.restrictPatch G Z i' j').obj B where
  e := restrictHom G r B.P
  comm := Section.ext (restrictLeg_pullback G Z r.u B.a) (restrictLeg_pullback G Z r.d B.a)

/-- Restriction of global pairs is natural in the patch diagram. -/
def restrictPairsIso :
    QuotientObject.restrictPatch G Z i j ⋙ pullPairs G Z r ≅
      QuotientObject.restrictPatch G Z i' j' :=
  NatIso.ofComponents (fun B => (Groupoid.isoEquivHom _ _).symm (restrictPairsHom G Z r B))
    (fun v => SectionPatch.Hom.ext ((restrictIso G r).hom.naturality v.e))

end Langlands.GroupScheme.FppfTorsor.Patch.Refinement
