import Langlands.Ngo.Hitchin.MarkingMap

/-! # Global sections accounting for changes of frame in the kernel -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin.Framing

variable {k Ω : Type u} [Field k] [Field Ω] (X : Over (Spec (.of k))) {C : Over X.left}
  (J₀ : CommGroupScheme C.left) {t : Spec (.of Ω) ⟶ Spec (.of k)}
  (p : Parameter X C (Over.mk t)) (x : Over.mk t ⟶ X)
  {T V : Over (Spec (.of Ω))}

local notation "Y" => Over.mk (projection X (Over.mk t))

def familyMark (T : Over (Spec (.of Ω))) : (Over.map (mark X x)).obj T ⟶ family Y T :=
  Over.homMk (Limits.pullback.lift (𝟙 T.left) (T.hom ≫ mark X x)
    (show 𝟙 T.left ≫ T.hom = (T.hom ≫ mark X x) ≫ projection X (Over.mk t) by simp))
    (Limits.pullback.lift_snd _ _ _)

@[reassoc] lemma familyMark_fst (T : Over (Spec (.of Ω))) :
    (familyMark X x T).left ≫ Limits.pullback.fst T.hom (projection X (Over.mk t)) = 𝟙 _ :=
  Limits.pullback.lift_fst _ _ _

lemma familyMark_natural (b : V ⟶ T) :
    familyMark X x V ≫ (Over.pullback (Y).hom).map b =
      (Over.map (mark X x)).map b ≫ familyMark X x T := by
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, Limits.pullback.lift_fst]
    erw [familyMark_fst_assoc, familyMark_fst, Category.comp_id]
    rfl
  · exact (Over.w _).trans (Over.w _).symm

lemma testMark_family (T : Over (Spec (.of Ω))) :
    (testMark X x T).hom ≫ (curveIso X p T).hom.left = (familyMark X x T).left := by
  apply Limits.pullback.hom_ext
  · rw [Category.assoc]
    have h : (curveIso X p T).hom.left ≫ Limits.pullback.fst T.hom (projection X (Over.mk t)) =
        projection X ((Over.map (Over.mk t).hom).obj T) :=
      (family_isPullback X (testProjection (Over.mk t) T)).flip.isoPullback_hom_fst
    refine (congrArg ((testMark X x T).hom ≫ ·) h).trans ?_
    refine Eq.trans ?_ (familyMark_fst X x T).symm
    exact (congrArg (· ≫ projection X ((Over.map (Over.mk t).hom).obj T))
      (Category.id_comp (mark X (testProjection (Over.mk t) T ≫ x)))).trans
      (mark_projection X (testProjection (Over.mk t) T ≫ x))
  · rw [Category.assoc]
    exact (congrArg ((testMark X x T).hom ≫ ·) (Over.w (curveIso X p T).hom)).trans
      ((testMark_curve X p x T).trans (Over.w (familyMark X x T)).symm)

/-- A section of the group on the test curve gives a section on the
reassociated family with the same projection into the coefficient group. -/
private theorem reassociateSection
    (s : Over.mk (𝟙 ((parameterTests X p).obj T).left) ⟶ (testCentralizer X J₀ p T).X) :
    ∃ c : family Y T ⟶ (centralizer X J₀ p).X,
      (curveIso X p T).hom.left ≫ c.left ≫ Limits.pullback.fst J₀.X.hom p.left =
        s.left ≫ Limits.pullback.fst J₀.X.hom (testParameter X p T).left := by
  let b := testCurveMap X p T
  let a := s.left ≫ Limits.pullback.fst J₀.X.hom (testParameter X p T).left
  have ha : a ≫ J₀.X.hom = b.left ≫ p.left := by
    unfold a
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
    have hs : s.left ≫ Limits.pullback.snd J₀.X.hom (testParameter X p T).left = 𝟙 _ := Over.w s
    rw [hs, Category.id_comp]
    rfl
  let d : Over.mk b.left ⟶ (centralizer X J₀ p).X :=
    Over.homMk (Limits.pullback.lift a b.left ha) (Limits.pullback.lift_snd _ _ _)
  let e := curveIso X p T
  refine ⟨e.inv ≫ d, ?_⟩
  have hh : e.hom.left ≫ (e.inv ≫ d).left = d.left :=
    congrArg Over.Hom.left (e.hom_inv_id_assoc d)
  rw [← Category.assoc, hh]
  exact Limits.pullback.lift_fst _ _ _

theorem eval_section (g : T ⟶ (markedGroup X J₀ p x).X)
    (s : Over.mk (𝟙 ((parameterTests X p).obj T).left) ⟶ (testCentralizer X J₀ p T).X)
    (h : toUnit (testMark X x T) ≫ s = frameEquiv X J₀ p x T g) :
    ∃ c : family Y T ⟶ (centralizer X J₀ p).X,
      familyMark X x T ≫ c = baseChangePointsEquiv (mark X x) (centralizer X J₀ p).toGrp T g := by
  obtain ⟨c,hc⟩ := reassociateSection X J₀ p s
  refine ⟨c,?_⟩
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · have hu : (toUnit (testMark X x T)).left = (testMark X x T).hom := by
      rw [toUnit_unique (toUnit (testMark X x T)) (Over.homMk (testMark X x T).hom)]
      rfl
    rw [Over.comp_left, ← testMark_family X p x, Category.assoc, Category.assoc, hc,
      baseChangePointsEquiv_left, Category.assoc]
    have he := frameEquiv_fst X J₀ p x g
    rw [← h, Over.comp_left, hu, Category.assoc] at he
    exact he
  · exact (Over.w _).trans (Over.w _).symm

variable {X J₀ p x} [Smooth J₀.X.hom]
  (P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t))) (centralizer X J₀ p))
  (E : RigidifiedRepresentation X J₀ p x)

attribute [local instance] testSmooth

theorem Marks.section_of_kernel {f : E.group.toGrp ⟶ P.group.toGrp}
    {q : (markedGroup X J₀ p x).toGrp ⟶ kernel f} (hq : Marks P E q)
    (g : T ⟶ (markedGroup X J₀ p x).X) (hg : g ≫ q.hom.hom = 1) :
    ∃ c : family Y T ⟶ (centralizer X J₀ p).X,
      familyMark X x T ≫ c = baseChangePointsEquiv (mark X x) (centralizer X J₀ p).toGrp T g := by
  have he : E.point (framedUnit X J₀ p x (1 : T ⟶ (markedGroup X J₀ p x).X)) =
      E.point (framedUnit X J₀ p x g) := by
    rw [← hq, ← hq, ← Category.assoc, ← Category.assoc, hg, MonObj.one_comp]
  obtain ⟨i⟩ := Groupoid.isIsomorphic_iff_nonempty_hom.mp ((E.point_eq_iff _ _).mp he)
  let G := (testCentralizer X J₀ p T).toGrp
  let a : trivial G ⟶ trivial G := i.torsorMap
  refine eval_section X J₀ p x g ((1 : Over.mk (𝟙 _) ⟶ G.X) ≫ a.iso.hom) ?_
  rw [← Category.assoc, MonObj.comp_one]
  have hc : frameEquiv X J₀ p x T 1 ≫ a.iso.hom = frameEquiv X J₀ p x T g := i.comm
  rwa [map_one] at hc

end Langlands.Ngo.Hitchin.Framing
