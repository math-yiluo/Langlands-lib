import Langlands.Stabilization.Geometric.Descent.ParameterComponentAction
import Langlands.Stabilization.Geometric.Descent.ParameterTorusAction
import Langlands.Stabilization.Geometric.Descent.ParameterCentralizer
import Langlands.Stabilization.Geometric.Descent.ParameterComparison

/-! # Mapping the intersection of Weyl groups onto the components of a centralizer -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.IdentityComponent GroupScheme.AlgebraicFundamentalGroup
open Singular Coefficient Elliptic Elliptic.KottwitzBoundaryProof Elliptic.DualRealization

section Lifting

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G C : GroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G} {c : C ⟶ G}
  {j : T.toGrp ⟶ C} {d : T ≅ T}

theorem normalizes_of_comp (hc : Mono c.hom.hom) (hj : j ≫ c = i) {x : rationalPoints C}
    (hn : IsNormalizingPoint i (rationalPoints.map c x) d) : IsNormalizingPoint j x d := by
  unfold IsNormalizingPoint at hn ⊢
  rw [rationalPoints.map_apply, ← hj, Category.assoc, ← innerIso_hom_comp,
    ← Category.assoc, ← Category.assoc (CommGroupScheme.groupHom d.hom)] at hn
  exact Grp.hom_ext _ _ ((cancel_mono c.hom.hom).mp (congrArg (fun u => u.hom.hom) hn))

/-- The Weyl action at a point lifts to its full centralizer precisely when
 it fixes that point on the torus. -/
theorem normalizer_lift (t : rationalPoints T.toGrp)
    (hc : (G.pointCentralizer (rationalPoints.map i t)).IsRepresentedBy c)
    (hi : IsMaximalTorus i) (hj : j ≫ c = i) :
    (∃ x, IsNormalizingPoint j x d) ↔ (∃ y, IsNormalizingPoint i y d) ∧
      t ≫ (CommGroupScheme.groupHom d.hom).hom.hom = t := by
  constructor
  · rintro ⟨x, hx⟩
    have hy := hx.comp c
    rw [hj] at hy
    exact ⟨⟨_, hy⟩, (ComponentAction.fixes_iff t hi hy).mpr
      (hc.2.le _ (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩))⟩
  · rintro ⟨⟨y, hy⟩, he⟩
    have hm := (ComponentAction.fixes_iff t hi hy).mp he
    rw [← hc.2] at hm
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hm
    exact ⟨x, normalizes_of_comp hc.1 hj (x := x) hy⟩

end Lifting

attribute [local instance] torus_smooth

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  [IsSeparated G.X.hom] {M : DualModel F G L} {N : DualModel F I R}
  {B : GaloisEllipticTriple F R} {s : centreRep (Elliptic.torusAction E.choice)}
local notation "K" => AlgebraicClosure F
local notation "GC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "bI" => EllipticPresentation.centralizerChoice E hi hI
local notation "W" => matrixWeyl N (bI)

omit [NumberField F] in
/-- Realize the Weyl group of the original centralizer as the geometric
 Weyl stabilizer of the given section. -/
theorem EllipticPresentation.weyl_iff (hG : IsConnectedReductive G)
    (d : (TC).obj E.choice.torus ≅ (TC).obj E.choice.torus) :
    (∃ w : W, ActsOnTorus (bI) w d) ↔
    (∃ y, E.choice.IsConjugationComparison K E.choice y d) ∧
      E.geometricSection ≫ (CommGroupScheme.groupHom d.hom).hom.hom = E.geometricSection := by
  have := hG.isAffineHom
  have := hG.smooth
  have hm := (maximalTorusBaseChange F K G E.choice.torus E.choice.inclusion E.choice.isMaximal.1
    E.choice.isMaximal.2.1).mp E.choice.isMaximal
  have hj : (GC).map (E.toCentralizer hi) ≫ (GC).map i = (GC).map E.choice.inclusion := by
    rw [← CategoryTheory.Functor.map_comp, E.toCentralizer_comp]
  refine Iff.trans ?_ (normalizer_lift (d := d) E.geometricSection (E.geometric_centralizer hi) hm hj)
  exact ⟨fun ⟨_, hw⟩ => hw.normalizes, fun h => ActsOnTorus.exists_weyl (a := bI) N h⟩

namespace MatchedPair

variable {h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum}
  (c : MatchedPair M h)

theorem above_reductive : IsConnectedReductive ((GC).obj c.ambient.H) := by
  obtain ⟨_, _, hm, _⟩ := c.above.common c.below
  exact hm.reductive

theorem above_maximal : IsMaximalTorus c.above.inclusion := by
  obtain ⟨_, _, hm, _⟩ := c.above.common c.below
  exact hm.maximal

/-- The full geometric centralizer at the endoscopic image of the section. -/
abbrev geometricCentralizer := fullCentralizer c.above_reductive
  (rationalPoints.map c.above.inclusion E.geometricSection)

abbrev geometricComponents := RationalComponentQuotient c.geometricCentralizer.group

/-- Compare a Weyl element and a geometric component through an action
 on the common torus. -/
def MatchesComponent (w : W) (q : c.geometricComponents) : Prop :=
  ∃ d, ActsOnTorus (bI) w d ∧ ComponentAction c.geometricCentralizer.hom c.above.inclusion q d

theorem matches_unique {w : W} {p q : c.geometricComponents}
    (hp : c.MatchesComponent w p) (hq : c.MatchesComponent w q) : p = q := by
  obtain ⟨d, hd, hp⟩ := hp
  obtain ⟨e, he, hq⟩ := hq
  rw [hd.unique he] at hp
  exact ComponentAction.component_unique c.above_reductive c.above_maximal
    (isSplitTorus_algebraicClosure _ E.choice.isMaximal.1) E.geometricSection hp hq

variable (hG : IsConnectedReductive G)

include hG in
theorem matches_iff (w : W) : (∃ q, c.MatchesComponent w q) ↔ w ∈ c.intersection := by
  constructor
  · rintro ⟨q, d, hw, hq⟩
    have hd := (ComponentAction.exists_component_iff c.above_reductive c.above_maximal
      E.geometricSection (d := d)).mp ⟨q, hq⟩
    exact (ActsOnTorus.inner_iff c.above hw).mpr hd.1
  · intro hw
    obtain ⟨d, hd⟩ := ActsOnTorus.exists_aut N w
    have hn := (ActsOnTorus.inner_iff c.above hd).mp hw
    have he := (EllipticPresentation.weyl_iff (E := E) (hi := hi) (hI := hI) (N := N) hG d).mp ⟨w, hd⟩
    obtain ⟨q, hq⟩ := (ComponentAction.exists_component_iff c.above_reductive c.above_maximal
      E.geometricSection (d := d)).mpr ⟨hn, he.2⟩
    exact ⟨q, d, hd, hq⟩

include hG in
theorem matches_exists (q : c.geometricComponents) : ∃ w : W, c.MatchesComponent w q := by
  obtain ⟨d, hd⟩ := ComponentAction.component_exists c.above_reductive c.above_maximal
    (isSplitTorus_algebraicClosure _ E.choice.isMaximal.1) E.geometricSection q
  have he := (ComponentAction.exists_component_iff c.above_reductive c.above_maximal
    E.geometricSection (d := d)).mp ⟨q, hd⟩
  obtain ⟨g, hg, hg'⟩ := (c.above.induced_iff_matrix (d := d)).mp he.1
  have hn := (M.compare E.choice E.choice d).mpr ⟨g, c.ambient.D.le hg, hg'⟩
  obtain ⟨w, hw⟩ := (EllipticPresentation.weyl_iff (E := E) (hi := hi) (hI := hI) (N := N) hG d).mpr
    ⟨hn, he.2⟩
  exact ⟨w, d, hw, hd⟩

/-- Send a common Weyl element to the component of an endoscopic
 normalizer representative. -/
def componentMap : c.intersection →* c.geometricComponents where
  toFun w := ((c.matches_iff hG w).mpr w.property).choose
  map_one' := c.matches_unique ((c.matches_iff hG (1 : c.intersection)).mpr (Subgroup.one_mem _)).choose_spec
    ⟨_, ActsOnTorus.one, ComponentAction.one _ _⟩
  map_mul' w v := by
    apply c.matches_unique ((c.matches_iff hG (w * v : c.intersection)).mpr (w * v).property).choose_spec
    obtain ⟨d, hd, hp⟩ := ((c.matches_iff hG w).mpr w.property).choose_spec
    obtain ⟨e, he, hq⟩ := ((c.matches_iff hG v).mpr v.property).choose_spec
    exact ⟨_, hd.mul he, hp.mul hq⟩

theorem componentMap_spec (w : c.intersection) : c.MatchesComponent w (c.componentMap hG w) :=
  ((c.matches_iff hG w).mpr w.property).choose_spec

theorem componentMap_surjective : Function.Surjective (c.componentMap hG) := by
  intro q
  obtain ⟨w, hw⟩ := c.matches_exists hG q
  let v : c.intersection := ⟨w, (c.matches_iff hG w).mp ⟨_, hw⟩⟩
  exact ⟨v, c.matches_unique (c.componentMap_spec hG v) hw⟩

end MatchedPair

end Langlands.Stabilization.Geometric.Descent.Parameter
