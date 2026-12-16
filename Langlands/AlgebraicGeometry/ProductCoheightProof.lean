import Langlands.AlgebraicGeometry.ProductCoheight

/-! # Coheight bounds by lifting strict generalizations -/

open AlgebraicGeometry CategoryTheory Order
open scoped ENat

universe u

namespace Langlands.AlgebraicGeometry

/-- Lift strict steps along `R` and use the uniform lower bound `c` at the last point. -/
private theorem add_coheight_le_of_lift {A B : Type*} [Preorder A] [Preorder B]
    (R : A → B → Prop) (c : ℕ∞)
    (bound : ∀ a b, R a b → c ≤ coheight b)
    (step : ∀ a b, R a b → ∀ a' > a, ∃ b' > b, R a' b')
    {a : A} {b : B} (hab : R a b) : c + coheight a ≤ coheight b := by
  have hne : ∃ p : LTSeries A, p.head = a := ⟨RelSeries.singleton _ a, rfl⟩
  rw [coheight_eq_iSup_head_eq a, ENat.add_biSup' hne]
  refine iSup₂_le fun p hp ↦ ?_
  subst a
  clear hne
  induction p using RelSeries.inductionOn generalizing b with
  | singleton x => simpa using bound x b hab
  | cons p x hx ih =>
    obtain ⟨b', hbb', hrel⟩ := step x b hab p.head hx
    rw [RelSeries.cons_length, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact (add_le_add (ih hrel) le_rfl).trans (coheight_add_one_le hbb')

private theorem coheight_image_le_of_flat {X Y : Scheme.{u}} (p : X ⟶ Y) [Flat p] (x : X) :
    coheight (p x) ≤ coheight x := by
  rw [← zero_add (coheight (p x))]
  refine add_coheight_le_of_lift (fun y x ↦ p x = y) 0 (fun _ _ _ ↦ bot_le) ?_ rfl
  rintro _ a rfl y hy
  obtain ⟨b, hb, he⟩ := Flat.generalizingMap p (Scheme.le_iff_specializes.mp hy.le)
  subst y
  refine ⟨b, lt_iff_le_not_ge.mpr ⟨hb, ?_⟩, rfl⟩
  exact fun h ↦ hy.not_ge ((Scheme.le_iff_specializes.mp h).map p.continuous)

private theorem coheight_add_fiber_le_of_flat {X Y : Scheme.{u}} (p : X ⟶ Y) [Flat p]
    (x : X) : coheight (p x) + coheight (p.asFiber x) ≤ coheight x := by
  refine add_coheight_le_of_lift (fun a b ↦ p.fiberι (p x) a = b) _ ?_ ?_ (p.fiberι_asFiber x)
  · rintro a _ rfl
    have ha : p (p.fiberι (p x) a) = p x := (p.fiberHomeo (p x) a).property
    simpa only [ha] using coheight_image_le_of_flat p (p.fiberι (p x) a)
  · rintro a _ rfl a' haa'
    refine ⟨p.fiberι (p x) a', ?_, rfl⟩
    have hi := (p.fiberι (p x)).isEmbedding.isInducing
    simp only [gt_iff_lt, lt_iff_le_not_ge, Scheme.le_iff_specializes,
      hi.specializes_iff] at haa' ⊢
    exact haa'

/-- The flat family bound and its specialization to products over a field. -/
theorem productCoheight : ProductCoheightStatement.{u} := by
  refine ⟨fun _ _ p _ x ↦ coheight_add_fiber_le_of_flat p x, ?_⟩
  intro K _ P X Y f g s t h z
  have : Flat f := MorphismProperty.of_isPullback h.flip inferInstance
  have hfib : IsPullback (f.fiberι (f z)) (f.fiberToSpecResidueField (f z)) f
      (X.fromSpecResidueField (f z)) := IsPullback.of_hasPullback _ _
  have : Flat (f.fiberι (f z) ≫ g) :=
    MorphismProperty.of_isPullback (hfib.paste_horiz h.flip).flip inferInstance
  have hg := coheight_image_le_of_flat (f.fiberι (f z) ≫ g) (f.asFiber z)
  rw [Scheme.Hom.comp_apply, f.fiberι_asFiber] at hg
  exact (add_le_add le_rfl hg).trans (coheight_add_fiber_le_of_flat f z)

end Langlands.AlgebraicGeometry
