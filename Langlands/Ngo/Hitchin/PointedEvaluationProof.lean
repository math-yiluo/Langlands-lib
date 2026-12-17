import Langlands.Ngo.Hitchin.PointedEvaluation

/-! # The evaluation square at a fixed mark -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.Ngo.Hitchin

/-- A pullback over the open `U` of the parameter scheme can instead be
formed over the full parameter scheme using the open `V` of the fibre. -/
private theorem pullbackOverOpen {A D F T C P : Scheme.{u}}
    {i : F ⟶ T} {p : F ⟶ D} {π : T ⟶ C} {j : D ⟶ C} (hf : IsPullback i p π j)
    (e : A ⟶ D) (W : D.Opens) {U : A.Opens} {V : F.Opens}
    (hu : U = e ⁻¹ᵁ W) (hv : V = p ⁻¹ᵁ W) {l : P ⟶ T} {q : P ⟶ U.toScheme}
    (hP : IsPullback l q π (U.ι ≫ e ≫ j)) :
    ∃ g : P ⟶ V.toScheme, g ≫ V.ι ≫ i = l ∧ IsPullback g (q ≫ U.ι) (V.ι ≫ p) e := by
  subst U V
  have he := isPullback_morphismRestrict e W
  have hp := isPullback_morphismRestrict p W
  have hr := hp.flip.paste_horiz hf
  rw [← Category.assoc, ← he.w, Category.assoc] at hP
  have hs := (hP.of_right' hr).paste_vert he
  rw [hp.w] at hs
  exact ⟨_, hr.lift_fst _ _ _, hs⟩

/-- Evaluation gives the cartesian square for pointed parameters and transfers
smoothness and geometric irreducibility as in Ngô, Lemma 5.3.2. -/
theorem pointedEvaluation : PointedEvaluationStatement.{u} := by
  intro B X A T C π rs a x P u V e t
  let m := fixedMark X x A
  let U := regularAt X rs a m
  let p := ((Over.pullback x.left).map π).left
  let W := pullback.fst C.hom x.left ⁻¹ᵁ rs
  have hf : IsPullback (pullback.fst T.hom x.left) p π.left (pullback.fst C.hom x.left) :=
    (family_isPullback (Over.mk x.left) π).flip
  have he : e ≫ pullback.fst C.hom x.left = mark X m ≫ a.left := pullback.lift_fst _ _ _
  have hu : U = e ⁻¹ᵁ W := by
    unfold W
    rw [← Scheme.Hom.comp_preimage, he, Scheme.Hom.comp_preimage]
    rfl
  have hv : V = p ⁻¹ᵁ W := by
    unfold W
    rw [← Scheme.Hom.comp_preimage, ← hf.w]
    rfl
  have hP : IsPullback (pointedLift X rs a π m ≫ cameralLift X π a) P.hom π.left
      (U.ι ≫ e ≫ pullback.fst C.hom x.left) := by
    rw [he, ← Category.assoc]
    exact pointed_toral_isPullback X rs a π m
  obtain ⟨g, hg, hs⟩ := pullbackOverOpen hf e W hu hv hP
  refine ⟨g, hg, hs, ?_⟩
  intro hsm hirr
  have hgs : Smooth g := MorphismProperty.of_isPullback hs.flip hsm
  have hgi : GeometricallyIrreducible g := MorphismProperty.of_isPullback hs.flip hirr
  refine ⟨hgs, hgi, ?_⟩
  intro ht ht' hsurj
  have hw : u ≫ A.hom = g ≫ V.ι ≫ t := by
    have h : g ≫ V.ι ≫ p = u ≫ e := hs.w
    rw [← Over.w (evaluateAtMark X a x), ← Category.assoc, ← h, Category.assoc,
      Category.assoc, Over.w]
  rw [hw]
  exact ⟨inferInstance, GeometricallyIrreducible.comp g (V.ι ≫ t)⟩

end Langlands.Ngo.Hitchin
