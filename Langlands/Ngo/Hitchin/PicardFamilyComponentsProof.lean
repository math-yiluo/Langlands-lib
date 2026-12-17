import Langlands.Ngo.Hitchin.PicardFamilyComponents
import Langlands.Ngo.Hitchin.RigidifiedComponentsProof
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothProof
import Langlands.GroupScheme.RelativeIdentityComponent.OverField
import Langlands.GroupScheme.IdentityComponentPowers
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints

/-! # Restriction and the open locus of equality of Picard components -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.EtaleFamilyComponents
open Langlands.AlgebraicGeometry.LangWeil.SpaceFamily (exists_lift_of_mem_range
  exists_lift_of_surjective)

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace PicardFamily

section Group

open IdentityComponent RelativeIdentityComponent

private theorem component_eq_iff {K : Type u} [Field K]
    (H : GroupScheme (Spec (CommRingCat.of K)))
    (r s : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H.X) :
    ConnectedComponents.mk (r.left (basePoint K)) = ConnectedComponents.mk (s.left (basePoint K)) ↔
      (s⁻¹ * r).left (basePoint K) ∈ identitySet H := by
  rw [← (translationComponents H s⁻¹).injective.eq_iff, translationComponents_point,
    translationComponents_point, inv_mul_cancel, ConnectedComponents.coe_eq_coe']
  rfl

private theorem component_iso {D D' : Scheme.{u}} (b : D ≅ D') (r s : D) :
    ConnectedComponents.mk r = ConnectedComponents.mk s ↔
      ConnectedComponents.mk (b.hom r) = ConnectedComponents.mk (b.hom s) := by
  refine ⟨fun h => congrArg b.hom.continuous.connectedComponentsMap h, fun h => ?_⟩
  have hy := congrArg b.inv.continuous.connectedComponentsMap h
  simp only [Continuous.connectedComponentsMap_mk, ← Scheme.Hom.comp_apply, Iso.hom_inv_id] at hy
  exact hy

variable {Y : Scheme.{u}} (G : GroupScheme Y) {K : Type u} [Field K]
    (q : Spec (CommRingCat.of K) ⟶ Y)

/-- Compare the fibre in the definition of a classifying component with the base-changed
group scheme, whose pullback factors are in the opposite order. -/
private theorem component_swap (r s : Over.mk q ⟶ G.X) :
    let T := 𝟙_ (Over (Spec (CommRingCat.of K)))
    let i : (Over.map q).obj T ⟶ Over.mk q := Over.homMk (𝟙 _) (by simp [T])
    let e := (baseChangePointsEquiv q G T).symm
    ConnectedComponents.mk (pullback.lift (f := q) (g := G.X.hom) (𝟙 _) r.left (by simp)
        (IsLocalRing.closedPoint K)) =
      ConnectedComponents.mk (pullback.lift (f := q) (g := G.X.hom) (𝟙 _) s.left (by simp)
        (IsLocalRing.closedPoint K)) ↔
    ConnectedComponents.mk ((e (i ≫ r)).left (basePoint K)) =
      ConnectedComponents.mk ((e (i ≫ s)).left (basePoint K)) := by
  intro T i e
  let b := pullbackSymmetry q G.X.hom
  have h (a : Over.mk q ⟶ G.X) :
      pullback.lift (𝟙 _) a.left (show 𝟙 _ ≫ q = a.left ≫ G.X.hom by simp) ≫ b.hom =
        (e (i ≫ a)).left := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd]
      have he := congrArg (fun z => z.left) ((baseChangePointsEquiv q G T).apply_symm_apply (i ≫ a))
      rw [baseChangePointsEquiv_left, Over.comp_left, show i.left = 𝟙 _ from rfl,
        Category.id_comp] at he
      exact he.symm
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst]
      exact (Over.w (e (i ≫ a))).symm
  rw [← h r, ← h s]
  exact component_iso b _ _

private theorem component_test {H : GroupScheme Y} (j : H ⟶ G)
    (hj : IsRelativeIdentityComponent G j) [GeometricallyConnected H.X.hom]
    (r s : Over.mk q ⟶ G.X) :
    ConnectedComponents.mk (pullback.lift (f := q) (g := G.X.hom) (𝟙 _) r.left (by simp)
        (IsLocalRing.closedPoint K)) =
      ConnectedComponents.mk (pullback.lift (f := q) (g := G.X.hom) (𝟙 _) s.left (by simp)
        (IsLocalRing.closedPoint K)) ↔
    (s⁻¹ * r).left (IsLocalRing.closedPoint K) ∈ Set.range j.hom.hom.left := by
  let T := 𝟙_ (Over (Spec (CommRingCat.of K)))
  let i : (Over.map q).obj T ⟶ Over.mk q := Over.homMk (𝟙 _) (by simp [T])
  let e := (baseChangePointsEquiv q G T).symm
  let F := (GroupScheme.baseChange q).obj G
  refine (component_swap G q r s).trans ((component_eq_iff F (e (i ≫ r)) (e (i ≫ s))).trans ?_)
  rw [← map_inv, ← map_mul, ← GrpObj.comp_inv, ← MonObj.comp_mul]
  have he := congrArg (fun z => z.left)
    ((baseChangePointsEquiv q G T).apply_symm_apply (i ≫ (s⁻¹ * r)))
  rw [baseChangePointsEquiv_left, Over.comp_left, show i.left = 𝟙 _ from rfl,
    Category.id_comp] at he
  have hr : pullback.fst G.X.hom q ⁻¹' Set.range j.hom.hom.left = identitySet F :=
    (range_of_isPullback (overPullback_isPullback q j.hom.hom)).symm.trans
      (range_eq_connectedComponent (hj.baseChange q))
  rw [← hr, Set.mem_preimage]
  exact (congrArg (fun f : Spec (CommRingCat.of K) ⟶ G.X.left =>
    f (IsLocalRing.closedPoint K) ∈ Set.range j.hom.hom.left) he).to_iff

/-- Pull back the relative identity component along the difference of the two points. -/
private theorem open_comparison [Smooth G.X.hom] {V : Over Y} (r s : V ⟶ G.X) :
    ∃ W : V.left.Opens, ∀ (p : Geometric Y) (t : Over.mk p.s ⟶ V),
      ConnectedComponents.mk (pullback.lift (f := p.s) (g := G.X.hom) (𝟙 _) (t ≫ r).left (by simp)
        (IsLocalRing.closedPoint p.K)) =
      ConnectedComponents.mk (pullback.lift (f := p.s) (g := G.X.hom) (𝟙 _) (t ≫ s).left (by simp)
        (IsLocalRing.closedPoint p.K)) ↔ t.left (IsLocalRing.closedPoint p.K) ∈ W := by
  obtain ⟨H, j, hj, -, hc⟩ := smoothStructure.1 Y G inferInstance
  let := hj.isOpenImmersion
  refine ⟨⟨(s⁻¹ * r).left ⁻¹' Set.range j.hom.hom.left,
    (IsOpenImmersion.isOpen_range _).preimage (s⁻¹ * r).left.continuous⟩, ?_⟩
  intro p t
  rw [component_test G p.s j hj, ← GrpObj.comp_inv, ← MonObj.comp_mul]
  rfl

end Group

/-- An open criterion for a predicate on geometric lifts descends from an fppf cover. -/
private theorem descend {Y : Scheme.{u}} {V T : Over Y} (f : V ⟶ T)
    [Flat f.left] [LocallyOfFinitePresentation f.left] [Surjective f.left]
    (D : ∀ p : Geometric Y, (Over.mk p.s ⟶ T) → Prop)
    (W : V.left.Opens) (hW : ∀ (p : Geometric Y) (v : Over.mk p.s ⟶ V),
      D p (v ≫ f) ↔ v.left (IsLocalRing.closedPoint p.K) ∈ W) :
    ∃ O : T.left.Opens, ∀ (p : Geometric Y) (t : Over.mk p.s ⟶ T),
      D p t ↔ t.left (IsLocalRing.closedPoint p.K) ∈ O := by
  refine ⟨⟨Set.range (W.ι ≫ f.left), (W.ι ≫ f.left).isOpenMap.isOpen_range⟩, ?_⟩
  intro p t
  have compare (g : Spec (CommRingCat.of p.K) ⟶ V.left) (hg : g ≫ f.left = t.left) :
      D p t ↔ g (IsLocalRing.closedPoint p.K) ∈ W := by
    let v : Over.mk p.s ⟶ V := Over.homMk g (by
      rw [← Over.w f, ← Category.assoc, hg, Over.w])
    have hv : v ≫ f = t := Over.OverMorphism.ext hg
    exact hv ▸ hW p v
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_lift_of_surjective f.left (Ω := p.K) t.left
    have hw := (compare g hg).mp h
    obtain ⟨w, hw'⟩ := (show g (IsLocalRing.closedPoint p.K) ∈ Set.range W.ι by
      rw [Scheme.Opens.range_ι]; exact hw)
    exact ⟨w, (congrArg f.left hw').trans
      (congrArg (fun a : Spec (CommRingCat.of p.K) ⟶ T.left => a (IsLocalRing.closedPoint p.K)) hg)⟩
  · intro h
    obtain ⟨g, hg⟩ := exists_lift_of_mem_range (W.ι ≫ f.left) (Ω := p.K) t.left h
    apply (compare (g ≫ W.ι) (by rw [Category.assoc, hg])).mpr
    exact (g (IsLocalRing.closedPoint p.K)).property

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A) (x : A ⟶ X)
  {V T : Over A.left}

/-- A lift to the torsor along the mark gives a frame after reindexing. -/
private theorem lift_frame (P : picardTest X J a T) (f : V ⟶ T)
    (l : V.left ⟶ P.X.left)
    (hl : l ≫ P.X.hom = f.left ≫ (markedTest X (testProjection A T ≫ x)).hom) :
    ∃ R : rigidifiedFiber X J a x V,
      R.torsor = (FppfTorsor.reindex J.toGrp ((parameterTests X a).map f)).obj P := by
  let Z := markedTest X (testProjection A V ≫ x)
  let g := ((parameterTests X a).map f).left
  have he : l ≫ P.X.hom = Z.hom ≫ g := hl.trans (testMark_natural X a x f)
  exact ⟨⟨_, (P.pullbackPointsEquiv g Z).symm (Over.homMk l he)⟩, rfl⟩

/-- The fibre product of the two torsors restricted to the mark gives simultaneous frames. -/
private theorem frame_cover (P Q : picardTest X J a T) :
    ∃ (V : Over A.left) (f : V ⟶ T),
      Flat f.left ∧ LocallyOfFinitePresentation f.left ∧ Surjective f.left ∧
      ∃ R S : rigidifiedFiber X J a x V,
        R.torsor = (FppfTorsor.reindex J.toGrp ((parameterTests X a).map f)).obj P ∧
        S.torsor = (FppfTorsor.reindex J.toGrp ((parameterTests X a).map f)).obj Q := by
  let m := (markedTest X (testProjection A T ≫ x)).hom
  let u := pullback.snd P.X.hom m
  let v := pullback.snd Q.X.hom m
  let l := pullback.fst u v
  let r := pullback.snd u v
  let V : Over A.left := Over.mk ((l ≫ u) ≫ T.hom)
  let f : V ⟶ T := Over.homMk (l ≫ u) rfl
  have h : l ≫ u = r ≫ v := pullback.condition
  obtain ⟨R, hR⟩ := lift_frame X J a x P f (l ≫ pullback.fst P.X.hom m) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]; rfl)
  obtain ⟨S, hS⟩ := lift_frame X J a x Q f (r ≫ pullback.fst Q.X.hom m) (by
    change _ = (l ≫ u) ≫ m
    rw [h, Category.assoc, pullback.condition, ← Category.assoc])
  exact ⟨V, f, inferInstanceAs (Flat (l ≫ u)), inferInstanceAs (LocallyOfFinitePresentation (l ≫ u)),
    inferInstanceAs (Surjective (l ≫ u)), R, S, hR, hS⟩

private theorem reindex_class (P : picardTest X J a T) (f : V ⟶ T)
    (p : Geometric A.left) (t : Over.mk p.s ⟶ V) :
    picardClass (testCurve X A (Over.mk p.s)) (testCentralizer X J a (Over.mk p.s))
      ((FppfTorsor.reindex J.toGrp ((parameterTests X a).map t)).obj
        ((FppfTorsor.reindex J.toGrp ((parameterTests X a).map f)).obj P)) =
    picardClass (testCurve X A (Over.mk p.s)) (testCentralizer X J a (Over.mk p.s))
      ((FppfTorsor.reindex J.toGrp ((parameterTests X a).map (t ≫ f))).obj P) := by
  rw [Functor.map_comp]
  exact picardClass_iso _ _ ((FppfTorsor.reindexComp J.toGrp ((parameterTests X a).map t)
    ((parameterTests X a).map f)).app P)

variable [Smooth J.X.hom] (h : GeometricCentralizersAffine X J a)

/-- Restriction of an assignment is induced by the reindexed torsor. -/
theorem stable : Stable (picardFamilies X J a h) := by
  rintro U V f _ ⟨P, rfl⟩
  let g := (Scheme.Etale.forget A.left).map f
  refine ⟨(FppfTorsor.reindex J.toGrp ((parameterTests X a).map g)).obj P, ?_⟩
  funext p t
  exact reindex_class X J a P g p t

variable [GeometricallyConnected (markedGroup X J a x).X.hom]

/-- The classifying maps detect equality of the unframed classes after restriction
at every geometric point of the test. -/
private theorem framed_open
    (E : RigidifiedRepresentation X J a x) (R S : rigidifiedFiber X J a x V) :
    ∃ W : V.left.Opens, ∀ (p : Geometric A.left) (t : Over.mk p.s ⟶ V),
      picardClass (testCurve X A (Over.mk p.s)) (testCentralizer X J a (Over.mk p.s))
        ((FppfTorsor.reindex J.toGrp ((parameterTests X a).map t)).obj R.torsor) =
      picardClass (testCurve X A (Over.mk p.s)) (testCentralizer X J a (Over.mk p.s))
        ((FppfTorsor.reindex J.toGrp ((parameterTests X a).map t)).obj S.torsor) ↔
      t.left (IsLocalRing.closedPoint p.K) ∈ W := by
  have : Smooth E.group.toGrp.X.hom := E.smooth
  obtain ⟨W, hW⟩ := open_comparison E.group.toGrp (E.point R) (E.point S)
  refine ⟨W, fun p t => ?_⟩
  obtain ⟨e, he⟩ := rigidifiedComponents B X A C J a x E p.K p.s
  let F := rigidifiedRestrict X J a x t
  have hcomp : E.component (F.obj R) = E.component (F.obj S) ↔
      t.left (IsLocalRing.closedPoint p.K) ∈ W := by
    let c (b : Over.mk p.s ⟶ E.group.X) := ConnectedComponents.mk
      (pullback.lift (f := p.s) (g := E.group.X.hom) (𝟙 _) b.left (by simp)
        (IsLocalRing.closedPoint p.K))
    change c (E.point (F.obj R)) = c (E.point (F.obj S)) ↔ _
    rw [E.point_natural t R, E.point_natural t S]
    exact hW p t
  rw [← e.injective.eq_iff, he, he] at hcomp
  exact hcomp

/-- The comparison on geometric fibres gives an open equality locus by descent. -/
theorem openEquality
    (E : RigidifiedRepresentation X J a x) : OpenEquality (picardFamilies X J a h) := by
  rintro U _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
  obtain ⟨V, f, hf, hl, hs, R, S, hR, hS⟩ := frame_cover X J a x P Q
  obtain ⟨W, hW⟩ := framed_open X J a x E R S
  refine descend f (fun p t => picardValues X J a h U P p t = picardValues X J a h U Q p t)
    W (fun p t => ?_)
  have hw := hW p t
  rw [hR, hS, reindex_class X J a P f p t, reindex_class X J a Q f p t] at hw
  exact hw

end PicardFamily

theorem picardFamilyComponents : PicardFamilyComponentsStatement.{u} := by
  rintro B X A C J _ a h x _ ⟨E⟩
  exact ⟨PicardFamily.stable X J a h, PicardFamily.openEquality X J a x h E⟩

end Langlands.Ngo.Hitchin
