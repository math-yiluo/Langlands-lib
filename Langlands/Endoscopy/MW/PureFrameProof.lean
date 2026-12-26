import Langlands.Endoscopy.MW.PureFrame

/-! # Assembly and change of base for pure forms -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
universe u
namespace PureChart

variable {F : Type u} [Field F] [CharZero F] {A : Component F}
  {p q r : Field.absoluteGaloisGroup F → (barSpec F ⟶ A.sc.X)}
  (C : PureChart A p) (D : PureChart A q) (E : PureChart A r)

omit [CharZero F] in
private theorem compare_apply {G H K : GroupScheme (Spec (CommRingCat.of F))}
    (e : LocalGroupIso H G (barSpec F)) (f : LocalGroupIso K G (barSpec F))
    {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (x : T ⟶ K.X) :
    e.toFun a ((compare e f).toFun a x) = f.toFun a x :=
  (e.toFun a).apply_symm_apply _

theorem relative_apply (σ : Field.absoluteGaloisGroup F) :
    C.s.toFun (𝟙 _) (C.relative D σ) = q σ * (p σ)⁻¹ :=
  (C.s.toFun (𝟙 _)).apply_symm_apply _

private theorem relative_lift {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F)
    (x : T ⟶ D.B.sc.X) :
    C.B.project ((compare C.s D.s).toFun a x) = (compare C.e D.e).toFun a (D.B.project x) := by
  apply (C.e.toFun a).injective
  rw [← C.lift, compare_apply, D.lift, compare_apply]

private theorem relative_inner (σ : Field.absoluteGaloisGroup F)
    {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (x : T ⟶ D.B.G.X) :
    (compare C.e D.e).toFun a x = MulAut.conj (C.B.project (a ≫ C.relative D σ))
      ((compare C.e D.e).toFun (a ≫ galArrow σ) x) := by
  have hs : C.s.toFun a (a ≫ C.relative D σ) = (a ≫ q σ) * (a ≫ p σ)⁻¹ := by
    have hs := C.s.naturality a (𝟙 _) (C.relative D σ)
    rw [Category.comp_id, relative_apply, MonObj.comp_mul, GrpObj.comp_inv] at hs
    exact hs
  apply (C.e.toFun a).injective
  rw [compare_apply, D.inner σ a, MulAut.conj_apply, MulAut.conj_apply, map_mul,
    map_mul, map_inv, ← C.lift, hs, C.inner σ a, compare_apply, MulAut.conj_apply]
  unfold Component.project
  rw [MonObj.mul_comp, GrpObj.inv_comp]
  group

private theorem compare_comp {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F)
    (x : T ⟶ E.B.G.X) :
    (compare C.e E.e).toFun a x =
      (compare C.e D.e).toFun a ((compare D.e E.e).toFun a x) := by
  apply (C.e.toFun a).injective
  rw [compare_apply, compare_apply, compare_apply]

private theorem relative_comp (σ : Field.absoluteGaloisGroup F) :
    C.relative E σ = (compare C.s D.s).toFun (𝟙 _) (D.relative E σ) * C.relative D σ := by
  apply (C.s.toFun (𝟙 _)).injective
  rw [map_mul, compare_apply, relative_apply, relative_apply, relative_apply]
  group

theorem relative_lc (hp : Frame.IsCocycle A p) (hq : Frame.IsCocycle A q) :
    IsLocallyConstant (C.relative D) :=
  (hq.1.mul hp.1.inv).comp (C.s.toFun (𝟙 _)).symm

private theorem gal_sc (σ : Field.absoluteGaloisGroup F) (x : barSpec F ⟶ C.B.sc.X) :
    C.s.toFun (𝟙 _) (galArrow σ ≫ x) =
      p σ * (galArrow σ ≫ C.s.toFun (𝟙 _) x) * (p σ)⁻¹ := by
  have hn := C.s.naturality (galArrow σ) (𝟙 _) x
  rw [Category.comp_id] at hn
  rw [C.innerSC σ, Category.id_comp, Category.id_comp, hn, MulAut.conj_apply]

private theorem gal (σ : Field.absoluteGaloisGroup F) (x : barSpec F ⟶ C.B.G.X) :
    C.e.toFun (𝟙 _) (galArrow σ ≫ x) =
      A.project (p σ) * (galArrow σ ≫ C.e.toFun (𝟙 _) x) * (A.project (p σ))⁻¹ := by
  have hn := C.e.naturality (galArrow σ) (𝟙 _) x
  rw [Category.comp_id] at hn
  rw [C.inner σ, Category.id_comp, Category.id_comp, hn, MulAut.conj_apply]

variable (c d : Field.absoluteGaloisGroup F → (barSpec F ⟶ C.B.sc.X))

/-- Change the base point of a cochain back to the initial group. -/
def translate (σ : Field.absoluteGaloisGroup F) : barSpec F ⟶ A.sc.X :=
  C.s.toFun (𝟙 _) (c σ) * p σ

theorem translate_relative : C.translate (C.relative D) = q := by
  funext σ
  rw [translate, relative_apply, inv_mul_cancel_right]

theorem translate_cocycle_iff (hp : Frame.IsCocycle A p) (hc : IsLocallyConstant c) :
    Frame.IsCocycle A (C.translate c) ↔ Frame.IsCocycle C.B c := by
  have ht : IsLocallyConstant (C.translate c) := (hc.comp (C.s.toFun (𝟙 _))).mul hp.1
  unfold Frame.IsCocycle
  rw [and_iff_right ht, and_iff_right hc]
  apply forall_congr'
  intro σ
  apply forall_congr'
  intro τ
  rw [← (C.s.toFun (𝟙 _)).injective.eq_iff, map_mul, gal_sc, translate, translate,
    translate, hp.2, MonObj.comp_mul]
  conv_rhs => rw [← mul_left_inj (p σ * (galArrow σ ≫ p τ))]
  simp only [mul_assoc, inv_mul_cancel_left]

private theorem projected_translate (σ : Field.absoluteGaloisGroup F) :
    A.project (C.translate c σ) = C.e.toFun (𝟙 _) (C.B.project (c σ)) * A.project (p σ) := by
  rw [← C.lift, translate]
  exact MonObj.mul_comp _ _ _

theorem translate_same_iff :
    Frame.SameImage A (C.translate c) (C.translate d) ↔ Frame.SameImage C.B c d := by
  unfold Frame.SameImage
  rw [(C.e.toFun (𝟙 _)).surjective.exists]
  apply exists_congr
  intro x
  apply forall_congr'
  intro σ
  rw [← (C.e.toFun (𝟙 _)).injective.eq_iff, map_mul, map_mul, map_inv, gal,
    projected_translate, projected_translate]
  conv_rhs => rw [← mul_left_inj (A.project (p σ))]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

variable {I : Type} {P : I → Field.absoluteGaloisGroup F → (barSpec F ⟶ A.sc.X)}
  (hP : ∀ i, Frame.IsCocycle A (P i)) (L : ∀ i, PureChart A (P i))

def frame (h : ∀ i, Frame.IsCocycle A (P i)) (M : ∀ i, PureChart A (P i)) :
    Frame (fun i => (M i).B) where
  ψ i j := compare (M i).e (M j).e
  ψsc i j := compare (M i).s (M j).s
  lift i j := (M i).relative_lift (M j)
  u i j := (M i).relative (M j)
  locallyConstant i j := (M i).relative_lc (M j) (h i) (h j)
  inner i j := (M i).relative_inner (M j)
  comp i j k := (M i).compare_comp (M j) (M k)
  comp_u i j k := (M i).relative_comp (M j) (M k)

theorem frame_isK (h : ∀ a, Frame.IsCocycle A a → ∃! i, Frame.SameImage A a (P i)) :
    (frame hP L).IsK := by
  constructor
  · intro i j
    apply ((L i).translate_cocycle_iff _ (hP i) ((L i).relative_lc (L j) (hP i) (hP j))).mp
    rw [translate_relative]
    exact hP j
  · intro i a ha
    have ht := ((L i).translate_cocycle_iff a (hP i) ha.1).mpr ha
    have he (j : I) : Frame.SameImage (L i).B a ((L i).relative (L j)) ↔
        Frame.SameImage A ((L i).translate a) (P j) := by
      rw [← translate_same_iff, translate_relative]
    obtain ⟨j, hj, hu⟩ := h _ ht
    exact ⟨j, (he j).mpr hj, fun k hk => hu k ((he k).mp hk)⟩

end PureChart

theorem pureFrame : PureFrameStatement.{u} := by
  intro F _ _ A I p hp h C
  exact ⟨PureChart.frame hp C, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    PureChart.frame_isK hp C h⟩

end Langlands.Endoscopy.MW
