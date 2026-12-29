import Langlands.Stabilization.Geometric.Descent.PureFamily
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain

/-! # Independent changes of representatives in a pure family -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.MW

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

universe u

variable {F : Type u} [Field F] [CharZero F] {A : Component F}

/-- Change a cocycle by a point of the simply connected group. -/
def adjust (p : Cochain A) (t : barSpec F ⟶ A.sc.X) : Cochain A :=
  fun σ => t * p σ * (galArrow σ ≫ t)⁻¹

theorem adjust_cocycle {p : Cochain A} (hp : Frame.IsCocycle A p)
    (t : barSpec F ⟶ A.sc.X) : Frame.IsCocycle A (adjust p t) := by
  have hA := A.cover.isSimplyConnected.isSemisimple.isConnectedReductive
  let : IsAffineHom A.sc.X.hom := hA.isAffineHom
  let : IsAffine A.sc.X.left := isAffine_of_isAffineHom A.sc.X.hom
  let : Smooth A.sc.X.hom := hA.smooth
  have ht : IsLocallyConstant (fun σ : Field.absoluteGaloisGroup F => galArrow σ ≫ t) :=
    TwistedElliptic.InnerFormCochain.isLocallyConstant_smul (G := A.sc) t
  refine ⟨((IsLocallyConstant.const t).mul hp.1).mul ht.inv, fun σ τ => ?_⟩
  have hm : galArrow (σ * τ) = galArrow σ ≫ galArrow τ :=
    GaloisCocycle.arrow_mul F (AlgebraicClosure F) σ τ
  simp only [adjust, hm, hp.2, Category.assoc, MonObj.comp_mul, GrpObj.comp_inv]
  group

private def conjugateChart {G H : GroupScheme (Spec (CommRingCat.of F))}
    (e : LocalGroupIso G H (barSpec F)) (z : barSpec F ⟶ H.X) :
    LocalGroupIso G H (barSpec F) where
  toFun a := (e.toFun a).trans (MulAut.conj (a ≫ z))
  naturality u a x := by
    change MulAut.conj ((u ≫ a) ≫ z) (e.toFun (u ≫ a) (u ≫ x)) =
      u ≫ MulAut.conj (a ≫ z) (e.toFun a x)
    rw [Category.assoc, e.naturality, MulAut.conj_apply, MulAut.conj_apply,
      MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]

variable {p q : Cochain A} (C : PureChart A p) (D : PureChart A q)
  (t u : barSpec F ⟶ A.sc.X)

/-- The underlying group and both structural maps are unchanged. -/
def adjustChart : PureChart A (adjust p t) where
  B := C.B
  e := conjugateChart C.e (A.project t)
  s := conjugateChart C.s t
  lift {_} a x := by
    change A.project (MulAut.conj (a ≫ t) (C.s.toFun a x)) =
      MulAut.conj (a ≫ A.project t) (C.e.toFun a (C.B.project x))
    rw [← C.lift, MulAut.conj_apply, MulAut.conj_apply]
    unfold Component.project
    rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]
  inner σ {_} a x := by
    change MulAut.conj (a ≫ A.project t) (C.e.toFun a x) =
      MulAut.conj (A.project (a ≫ adjust p t σ))
        (MulAut.conj ((a ≫ galArrow σ) ≫ A.project t) (C.e.toFun (a ≫ galArrow σ) x))
    rw [C.inner σ a]
    simp only [adjust, Component.project, MulAut.conj_apply, MonObj.comp_mul, GrpObj.comp_inv,
      MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]
    group
  innerSC σ {_} a x := by
    change MulAut.conj (a ≫ t) (C.s.toFun a x) =
      MulAut.conj (a ≫ adjust p t σ)
        (MulAut.conj ((a ≫ galArrow σ) ≫ t) (C.s.toFun (a ≫ galArrow σ) x))
    rw [C.innerSC σ a]
    simp only [adjust, MulAut.conj_apply, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
    group

omit [CharZero F] in
private theorem compare_apply {G H J : GroupScheme (Spec (CommRingCat.of F))}
    (e : LocalGroupIso H G (barSpec F)) (f : LocalGroupIso J G (barSpec F))
    {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (x : T ⟶ J.X) :
    e.toFun a ((PureChart.compare e f).toFun a x) = f.toFun a x :=
  (e.toFun a).apply_symm_apply _

private def correction : barSpec F ⟶ C.B.sc.X :=
  (C.s.toFun (𝟙 _)).symm (t⁻¹ * u)

private theorem correction_apply {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) :
    C.s.toFun a (a ≫ correction C t u) = (a ≫ t)⁻¹ * (a ≫ u) := by
  have h := C.s.naturality a (𝟙 _) (correction C t u)
  rw [Category.comp_id, correction, MulEquiv.apply_symm_apply, MonObj.comp_mul,
    GrpObj.comp_inv] at h
  exact h

private theorem adjust_e {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F)
    (x : T ⟶ C.B.G.X) :
    (adjustChart C t).e.toFun a x = MulAut.conj (a ≫ A.project t) (C.e.toFun a x) := rfl

private theorem adjust_comparison {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F)
    (x : T ⟶ D.B.G.X) :
    (PureChart.compare (adjustChart C t).e (adjustChart D u).e).toFun a x =
      MulAut.conj (C.B.project (a ≫ correction C t u)) ((PureChart.compare C.e D.e).toFun a x) := by
  apply ((adjustChart C t).e.toFun a).injective
  rw [compare_apply, adjust_e, adjust_e, MulAut.conj_apply, MulAut.conj_apply,
    MulAut.conj_apply, map_mul, map_mul, map_inv, ← C.lift, correction_apply, compare_apply]
  simp only [Component.project, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]
  group

private theorem adjust_s (x : barSpec F ⟶ C.B.sc.X) :
    (adjustChart C t).s.toFun (𝟙 _) x = t * C.s.toFun (𝟙 _) x * t⁻¹ := by
  change MulAut.conj (𝟙 _ ≫ t) (C.s.toFun (𝟙 _) x) = _
  rw [Category.id_comp, MulAut.conj_apply]

private theorem gal_sc (σ : Field.absoluteGaloisGroup F) (x : barSpec F ⟶ C.B.sc.X) :
    C.s.toFun (𝟙 _) (galArrow σ ≫ x) =
      p σ * (galArrow σ ≫ C.s.toFun (𝟙 _) x) * (p σ)⁻¹ := by
  have hn := C.s.naturality (galArrow σ) (𝟙 _) x
  rw [Category.comp_id] at hn
  rw [C.innerSC σ, Category.id_comp, Category.id_comp, hn, MulAut.conj_apply]

private theorem adjust_relative (σ : Field.absoluteGaloisGroup F) :
    (adjustChart C t).relative (adjustChart D u) σ =
      correction C t u * C.relative D σ * (galArrow σ ≫ correction C t u)⁻¹ := by
  apply ((adjustChart C t).s.toFun (𝟙 _)).injective
  rw [PureChart.relative_apply, adjust_s, map_mul, map_mul, map_inv, gal_sc,
    PureChart.relative_apply, correction, MulEquiv.apply_symm_apply]
  simp only [adjust, MonObj.comp_mul, GrpObj.comp_inv]
  group

/-- The element changing each relative comparison is the quotient of the two
individual changes, expressed in the target chart. -/
theorem adjust_equivalent {I : Type} {P : I → Cochain A}
    (hP : ∀ i, Frame.IsCocycle A (P i)) (L : ∀ i, PureChart A (P i))
    (z : I → (barSpec F ⟶ A.sc.X)) :
    (PureChart.frame hP L).Equivalent
      (PureChart.frame (fun i => adjust_cocycle (hP i) (z i))
        (fun i => adjustChart (L i) (z i))) := by
  refine ⟨fun i j => correction (L i) (z i) (z j), ?_, ?_⟩
  · intro i j T a x
    exact adjust_comparison (L i) (L j) (z i) (z j) a x
  · intro i j σ
    exact adjust_relative (L i) (L j) (z i) (z j) σ

end Langlands.Stabilization.Geometric.Descent.PureFamily
