import Langlands.GroupScheme.OrbitFrameTorsor
import Langlands.GroupScheme.SchemeAction
import Langlands.GroupScheme.SchemeActionOfPointLaws
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # The equalizer construction of the frame torsor -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H : GroupScheme S} {X U : Over S}

private theorem isIso_frameChart (b : SchemeAction H X)
    (ht : ∀ {V : Over S} (x y : V ⟶ X), ∃! h : V ⟶ H.X, b.act h x = y)
    (s : U ⟶ X) :
    IsIso (lift (b.act (fst H.X U) (snd H.X U ≫ s)) (snd H.X U)) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro V
  rw [Function.bijective_iff_existsUnique]
  intro z
  change ∃! w : V ⟶ H.X ⊗ U,
    w ≫ lift (b.act (fst H.X U) (snd H.X U ≫ s)) (snd H.X U) = z
  obtain ⟨h, hh, hu⟩ := ht (z ≫ snd X U ≫ s) (z ≫ fst X U)
  refine ⟨lift h (z ≫ snd X U), ?_, ?_⟩
  · dsimp only
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SchemeAction.naturality, lift_fst, lift_snd_assoc,
        Category.assoc, hh]
    · rw [Category.assoc, lift_snd, lift_snd]
  · intro w hw
    have h₂ := congrArg (· ≫ snd X U) hw
    have h₁ := congrArg (· ≫ fst X U) hw
    rw [Category.assoc, lift_snd] at h₂
    rw [Category.assoc, lift_fst, SchemeAction.naturality, ← Category.assoc w (snd H.X U),
      h₂, Category.assoc] at h₁
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      exact hu _ h₁
    · rw [lift_snd, h₂]

/-- A local frame identifies the base change of the solution scheme with
the group. Descend smoothness along the given fppf cover. -/
theorem smooth_of_local_frame [Smooth H.X.hom] (b : SchemeAction H X)
    (ht : ∀ {V : Over S} (x y : V ⟶ X), ∃! h : V ⟶ H.X, b.act h x = y)
    (s : U ⟶ X) [Flat U.hom] [LocallyOfFinitePresentation U.hom] [Surjective U.hom] :
    Smooth X.hom := by
  let f := lift (b.act (fst H.X U) (snd H.X U ≫ s)) (snd H.X U)
  have : IsIso f := isIso_frameChart b ht s
  have : IsIso f.left := inferInstanceAs (IsIso ((Over.forget S).map f))
  have hf' : f ≫ snd X U = snd H.X U := lift_snd _ _
  have hf : f.left ≫ pullback.snd X.hom U.hom = pullback.snd H.X.hom U.hom :=
    congrArg CommaMorphism.left hf'
  have : IsZariskiLocalAtTarget @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have := instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
    @Smooth.{u}
  apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) (f := X.hom) (g := U.hom)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  rw [← IsIso.inv_hom_id_assoc f.left (pullback.snd X.hom U.hom), hf]
  infer_instance

private theorem restrict_to_equalizer {Z : Over S} (b : SchemeAction H X)
    (a d : X ⟶ Z)
    (hc : ∀ {V : Over S} (x : V ⟶ X), x ≫ a = x ≫ d → ∀ h : V ⟶ H.X,
      b.act h x ≫ a = b.act h x ≫ d) :
    ∃ e : SchemeAction H (equalizer a d), ∀ {V : Over S} (h : V ⟶ H.X)
      (t : V ⟶ equalizer a d),
      e.act h t ≫ equalizer.ι a d = b.act h (t ≫ equalizer.ι a d) := by
  let j := equalizer.ι a d
  let f := equalizer.lift (b.act (fst H.X (equalizer a d)) (snd _ _ ≫ j))
    (hc _ (by rw [Category.assoc, Category.assoc, equalizer.condition]) _)
  have hf {V : Over S} (h : V ⟶ H.X) (t : V ⟶ equalizer a d) :
      lift h t ≫ f ≫ j = b.act h (t ≫ j) := by
    rw [show f ≫ j = _ from equalizer.lift_ι _ _, SchemeAction.naturality, lift_fst,
      lift_snd_assoc]
  refine ⟨schemeActionOfPointLaws f ?_ ?_, fun h t => ?_⟩
  · intro V t
    apply (cancel_mono j).mp
    rw [Category.assoc, hf, SchemeAction.act_one]
  · intro V h h' t
    apply (cancel_mono j).mp
    rw [Category.assoc, Category.assoc, hf, hf, Category.assoc, hf, SchemeAction.act_mul]
  · exact (Category.assoc _ f j).trans (hf h t)

theorem orbitFrameTorsor : OrbitFrameTorsorStatement.{u} := by
  intro S H G _ Z k P a d hl hc ht
  let b := SchemeAction.restrict P.action k
  obtain ⟨e, he⟩ := restrict_to_equalizer b a d (by
    intro V x hx h
    rw [SchemeAction.restrict_act]
    exact hc _ hx h)
  let j := equalizer.ι a d
  have hj {V : Over S} (t : V ⟶ equalizer a d) : (t ≫ j) ≫ a = (t ≫ j) ≫ d := by
    rw [Category.assoc, Category.assoc, equalizer.condition]
  have he' {V : Over S} (h : V ⟶ H.X) (t : V ⟶ equalizer a d) :
      e.act h t ≫ j = (h ≫ k.hom.hom) • (t ≫ j) :=
    (he h t).trans (SchemeAction.restrict_act P.action k h _)
  have ht' {V : Over S} (x y : V ⟶ equalizer a d) : ∃! h : V ⟶ H.X, e.act h x = y := by
    simp_rw [← cancel_mono j, he']
    exact ht _ _ (hj x) (hj y)
  obtain ⟨U, hfl, hfp, hsu, x, hx⟩ := hl
  let s := equalizer.lift x hx
  have hsm := smooth_of_local_frame e ht' s
  have : Surjective (s.left ≫ (equalizer a d).hom) := by rwa [Over.w s]
  let Q : FppfTorsor H := {
    X := equalizer a d
    action := e
    flat := inferInstance
    lfp := inferInstance
    surjective := Surjective.of_comp s.left _
    isIso_leftSMul := by
      let := e
      exact ModObj.isIso_leftSMul_iff.mpr fun _ x y => ht' x y }
  refine ⟨⟨Q, j, inferInstance, equalizer.condition a d, ?_, he'⟩, hsm⟩
  intro V x hx
  exact ⟨equalizer.lift x hx, equalizer.lift_ι x hx⟩

end Langlands.GroupScheme.FppfTorsor
