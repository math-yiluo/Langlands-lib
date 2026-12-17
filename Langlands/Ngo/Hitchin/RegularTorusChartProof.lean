import Langlands.Ngo.Hitchin.RegularTorusChart

/-! # Restriction of a mark and character evaluation to a test curve -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme

universe u v

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {A : Over B}

/-- A varying mark is preserved by every change of parameters. -/
private lemma mark_isPullback {A' : Over B} (x : A ⟶ X) (f : A' ⟶ A) :
    IsPullback f.left (mark X (f ≫ x)) (mark X x) ((Over.pullback X.hom).map f).left := by
  refine IsPullback.of_bot ?_ ?_ (family_isPullback X f)
  · rw [mark_projection, mark_projection]
    exact IsPullback.id_vert _
  · have h : IsPullback (projection X A) (family X A).hom A.hom X.hom :=
      IsPullback.of_hasPullback _ _
    apply h.hom_ext
    · rw [Category.assoc, mark_projection, Category.comp_id, Category.assoc,
        (family_isPullback X f).w, mark_projection_assoc]
    · rw [Category.assoc, Category.assoc, Over.w]
      simp only [mark, family, Over.pullback_obj_hom, pullback.lift_snd, Over.comp_left]

/-- On projecting to the original group, the comparison in `testTransition`
reduces to precomposition by the projection of the piece. -/
private lemma testTransition_point {C : Over X.left} (J : CommGroupScheme C.left)
    (a : Parameter X C A) (R : Over A.left) (L : Over (family X A).left)
    (g : L ⟶ (centralizer X J a).X) :
    baseChangePointsEquiv (testParameter X a R).left J.toGrp
        ((Over.pullback (testCurveMap X a R).left).obj L) (testTransition X J a g R) =
      testPieceMap X a L R ≫ baseChangePointsEquiv a.left J.toGrp L g := by
  apply Over.OverMorphism.ext
  let f : (family X ((Over.map A.hom).obj R)).left ⟶ (family X A).left :=
    (testCurveMap X a R).left
  change (((Over.pullback f).map g).left ≫
      (Descent.pullbackComparison a.left f (f ≫ a.left) rfl J.toGrp).hom.hom.hom.left)
      ≫ pullback.fst J.X.hom (f ≫ a.left) =
    pullback.fst L.hom f ≫ g.left ≫ pullback.fst J.X.hom a.left
  erw [Category.assoc, Descent.pullbackComparison_hom_fst,
    ← Category.assoc (pullback.fst L.hom f)]
  exact pullback.lift_fst_assoc _ _ _ _

/-- A mark on a separated curve is closed and cartesian under base change,
and transition values in the torus chart pull back character by character. -/
theorem regularTorusChart : RegularTorusChartStatement.{u,v} := by
  intro B X _ A T C rs π P J a x R f
  refine ⟨?_, mark_isPullback X x (testProjection A R), ?_⟩
  · have : IsClosedImmersion (mark X x ≫ projection X A) := by
      rw [mark_projection]
      infer_instance
    exact IsClosedImmersion.of_comp _ (projection X A)
  · intro M _ H L E g χ
    exact (congrArg (fun t => H.ev (E.restrict (testPieceMap X a L R)) t (Multiplicative.ofAdd χ))
      (testTransition_point X J a R L g)).trans
        (H.natural E (testPieceMap X a L R) (baseChangePointsEquiv a.left J.toGrp L g) χ)

end Langlands.Ngo.Hitchin
