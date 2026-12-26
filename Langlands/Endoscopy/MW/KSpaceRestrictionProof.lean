import Langlands.Endoscopy.MW.KSpaceProof
import Langlands.Endoscopy.MW.KSpaceRestriction
import Langlands.GroupScheme.EvenOrthogonalForm.GaloisStage
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Construction on the selected real components -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
namespace PointedFamily

private def testAut {G : GroupScheme (Spec (CommRingCat.of ℝ))} (θ : G ≅ G) (T : RealTest) :
    (T ⟶ G.X) ≃* (T ⟶ G.X) where
  toFun x := x ≫ θ.hom.hom.hom
  invFun x := x ≫ θ.inv.hom.hom
  left_inv x := by
    change x ≫ (θ.hom ≫ θ.inv).hom.hom = x
    rw [θ.hom_inv_id]
    exact Category.comp_id x
  right_inv x := by
    change x ≫ (θ.inv ≫ θ.hom).hom.hom = x
    rw [θ.inv_hom_id]
    exact Category.comp_id x
  map_mul' x y := MonObj.mul_comp _ _ _

private theorem descendReal {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    (e : LocalGroupIso G G (barSpec ℝ))
    (h : ∀ (σ : Gamma) {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ G.X),
      e.toFun a x = e.toFun (a ≫ galArrow σ) x) :
    ∃ θ : G ≅ G, ∀ {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ G.X),
      x ≫ θ.hom.hom.hom = e.toFun a x := by
  let : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  let : FiniteDimensional ℝ (AlgebraicClosure ℝ) :=
    (IsAlgClosure.equiv ℝ ℂ (AlgebraicClosure ℝ)).toLinearEquiv.finiteDimensional
  let : IsGalois ℝ (AlgebraicClosure ℝ) := IsAlgClosure.isGalois _ _
  have he : e.IsIndependent := LocalGroupIso.isIndependent_of_galois (K := ℝ)
    (L := AlgebraicClosure ℝ) e h
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc ℝ (AlgebraicClosure ℝ)
  have : Surjective (barSpec ℝ).hom := hs
  have : Flat (barSpec ℝ).hom := hf
  have : QuasiCompact (barSpec ℝ).hom := hq
  refine ⟨e.descend he, fun {T} a x => ?_⟩
  change x ≫ (e.toLocalGroupHom.descend he).hom.hom = _
  refine (e.toLocalGroupHom.comp_descend he T x).trans ?_
  have hx := e.toLocalGroupHom.comp_value he (𝟙 T) a x
  rw [Category.id_comp, Category.id_comp] at hx
  exact hx

variable (D : PointedFamily)

private theorem diagonal (i : D.group.Index) {T : RealTest} (a : T ⟶ barSpec ℝ)
    (x : T ⟶ (D.group.component i).G.X) : (D.f.ψ i i).toFun a x = x := by
  apply ((D.f.ψ i i).toFun a).injective
  exact (D.f.comp i i i a x).symm

private theorem unit (i : D.group.Index) (σ : Gamma) : D.f.u i i σ = 1 := by
  apply ((D.f.ψsc i i).toFun (𝟙 _)).injective
  rw [map_one]
  exact mul_right_cancel ((D.f.comp_u i i i σ).symm.trans (one_mul _).symm)

private theorem atBase : Descends (D.group.component D.base) D.twist (D.f.u D.base D.base) 1 := by
  intro σ
  rw [D.unit, Component.project, MonObj.one_comp, MonObj.one_comp, MonObj.comp_one]

abbrev Geom := barSpec ℝ ⟶ (D.group.component D.base).G.X

/-- Pull the action at the point `t` back to the given component over the complex field. -/
private def localAction (i : D.group.Index) (t : D.Geom) :
    LocalGroupIso (D.group.component i).G (D.group.component i).G (barSpec ℝ) where
  toFun {T} a := (((D.f.ψ D.base i).toFun a).trans (testAut D.twist T)).trans
    ((MulAut.conj (a ≫ t)).trans ((D.f.ψ i D.base).toFun a))
  naturality b a x := by
    change (D.f.ψ i D.base).toFun (b ≫ a)
      (MulAut.conj ((b ≫ a) ≫ t) ((D.f.ψ D.base i).toFun (b ≫ a) (b ≫ x) ≫
        D.twist.hom.hom.hom)) = b ≫ (D.f.ψ i D.base).toFun a
      (MulAut.conj (a ≫ t) ((D.f.ψ D.base i).toFun a x ≫ D.twist.hom.hom.hom))
    rw [← LocalGroupIso.naturality, LocalGroupIso.naturality (D.f.ψ D.base i),
      MulAut.conj_apply, MulAut.conj_apply, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
      Category.assoc, Category.assoc]

private theorem localAction_apply (i : D.group.Index) (t : D.Geom)
    {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ (D.group.component i).G.X) :
    (D.f.ψ D.base i).toFun a ((D.localAction i t).toFun a x) =
      (a ≫ t) * ((D.f.ψ D.base i).toFun a x ≫ D.twist.hom.hom.hom) * (a ≫ t)⁻¹ := by
  change (D.f.ψ D.base i).toFun a ((D.f.ψ i D.base).toFun a
      (MulAut.conj (a ≫ t) ((D.f.ψ D.base i).toFun a x ≫ D.twist.hom.hom.hom))) = _
  rw [← D.f.comp, D.diagonal, MulAut.conj_apply]

private theorem action (i : D.group.Index) (t : D.Geom)
    (ht : Descends (D.group.component D.base) D.twist (D.f.u D.base i) t) :
    ∃ θ : (D.group.component i).G ≅ (D.group.component i).G,
      ∀ {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ (D.group.component i).G.X),
      (D.f.ψ D.base i).toFun a (x ≫ θ.hom.hom.hom) =
        (a ≫ t) * ((D.f.ψ D.base i).toFun a x ≫ D.twist.hom.hom.hom) * (a ≫ t)⁻¹ := by
  have hg : ∀ (σ : Gamma) {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ (D.group.component i).G.X),
      (D.localAction i t).toFun a x = (D.localAction i t).toFun (a ≫ galArrow σ) x := by
    intro σ T a x
    let b := (D.group.component D.base).project (a ≫ D.f.u D.base i σ)
    have he : (a ≫ t) * (b ≫ D.twist.hom.hom.hom) = b * ((a ≫ galArrow σ) ≫ t) := by
      have ht' := congrArg (fun z => a ≫ z) (ht σ)
      simpa only [b, Component.project, MonObj.comp_mul, Category.assoc] using ht'
    apply ((D.f.ψ D.base i).toFun a).injective
    rw [D.localAction_apply, D.f.inner D.base i σ a x, D.f.inner D.base i σ a,
      D.localAction_apply, MulAut.conj_apply, MulAut.conj_apply, MonObj.mul_comp,
      MonObj.mul_comp, GrpObj.inv_comp]
    rw [show b ≫ D.twist.hom.hom.hom = (a ≫ t)⁻¹ * (b * ((a ≫ galArrow σ) ≫ t)) from
      (eq_inv_mul_iff_mul_eq.mpr he)]
    group
    rfl
  obtain ⟨θ, hθ⟩ := descendReal (D.localAction i t) hg
  refine ⟨θ, fun {T} a x => ?_⟩
  rw [hθ a, D.localAction_apply]

private theorem base_fixed : FixedImage (D.group.component D.base) D.twist (D.f.u D.base D.base) :=
  fixedImage_iff.mpr ⟨1, D.atBase⟩

private def baseIndex : D.Selected := ⟨D.base, D.base_fixed⟩

private structure Chart (i : D.Selected) where
  t : D.Geom
  θ : (D.component i).G ≅ (D.component i).G
  desc : Descends (D.group.component D.base) D.twist (D.f.u D.base i) t
  equivariant : ∀ {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ (D.component i).G.X),
      (D.f.ψ D.base i).toFun a (x ≫ θ.hom.hom.hom) =
        (a ≫ t) * ((D.f.ψ D.base i).toFun a x ≫ D.twist.hom.hom.hom) * (a ≫ t)⁻¹

private theorem charts : ∃ L : ∀ i, D.Chart i, (L D.baseIndex).θ = D.twist := by
  classical
  have he (i : D.Selected) : Nonempty (D.Chart i) := by
    obtain ⟨t, ht⟩ := fixedImage_iff.mp i.property
    obtain ⟨θ, hθ⟩ := D.action i t ht
    exact ⟨⟨t, θ, ht, hθ⟩⟩
  let b : D.Chart D.baseIndex := ⟨1, D.twist, D.atBase, by
    intro T a x
    change T ⟶ (D.group.component D.base).G.X at x
    change (D.f.ψ D.base D.base).toFun a (x ≫ D.twist.hom.hom.hom) =
      (a ≫ (1 : D.Geom)) * ((D.f.ψ D.base D.base).toFun a x ≫ D.twist.hom.hom.hom) * _
    rw [D.diagonal, D.diagonal, MonObj.comp_one, one_mul, inv_one, mul_one]⟩
  refine ⟨Function.update (fun i => (he i).some) D.baseIndex b, ?_⟩
  rw [Function.update_self]

variable {D} (L : ∀ i, D.Chart i)

private def shift (i j : D.Selected) : barSpec ℝ ⟶ (D.component i).G.X :=
  (D.f.ψ i D.base).toFun (𝟙 _) ((L j).t * (L i).t⁻¹)

private theorem shift_apply (i j : D.Selected) {T : RealTest} (a : T ⟶ barSpec ℝ) :
    (D.f.ψ D.base i).toFun a (a ≫ shift L i j) = (a ≫ (L j).t) * (a ≫ (L i).t)⁻¹ := by
  rw [shift, ← LocalGroupIso.naturality, Category.comp_id, ← D.f.comp, D.diagonal,
    MonObj.comp_mul, GrpObj.comp_inv]

private theorem shift_one (i j : D.Selected) :
    (D.f.ψ D.base i).toFun (𝟙 _) (shift L i j) = (L j).t * (L i).t⁻¹ := by
  rw [shift, ← D.f.comp, D.diagonal]

private theorem intertwine (i j : D.Selected) {T : RealTest} (a : T ⟶ barSpec ℝ)
    (x : T ⟶ (D.component j).G.X) :
    (D.f.ψ i j).toFun a (x ≫ (L j).θ.hom.hom.hom) * (a ≫ shift L i j) =
      (a ≫ shift L i j) * ((D.f.ψ i j).toFun a x ≫ (L i).θ.hom.hom.hom) := by
  apply ((D.f.ψ D.base i).toFun a).injective
  rw [map_mul, map_mul, shift_apply, ← D.f.comp, (L j).equivariant,
    (L i).equivariant, ← D.f.comp]
  group

private theorem shift_comp (i j k : D.Selected) :
    shift L i k = (D.f.ψ i j).toFun (𝟙 _) (shift L j k) * shift L i j := by
  apply ((D.f.ψ D.base i).toFun (𝟙 _)).injective
  rw [map_mul, ← D.f.comp, shift_one, shift_one, shift_one]
  group

private theorem project_comp (D : PointedFamily) (i j : D.group.Index) (σ : Gamma) :
    (D.group.component D.base).project (D.f.u D.base j σ) =
    (D.f.ψ D.base i).toFun (𝟙 _) ((D.group.component i).project (D.f.u i j σ)) *
      (D.group.component D.base).project (D.f.u D.base i σ) := by
  rw [D.f.comp_u D.base i j, ← D.f.lift]
  exact MonObj.mul_comp _ _ _

private theorem gal_apply (D : PointedFamily) (i : D.group.Index) (σ : Gamma)
    (x : barSpec ℝ ⟶ (D.group.component i).G.X) :
    (D.f.ψ D.base i).toFun (𝟙 _) (galArrow σ ≫ x) =
      let u := (D.group.component D.base).project (D.f.u D.base i σ)
      u * (galArrow σ ≫ (D.f.ψ D.base i).toFun (𝟙 _) x) * u⁻¹ := by
  have hn := (D.f.ψ D.base i).naturality (galArrow σ) (𝟙 _) x
  rw [Category.comp_id] at hn
  rw [D.f.inner D.base i σ, Category.id_comp, Category.id_comp, hn, MulAut.conj_apply]

private theorem changeChart {M : Type*} [Group M] (g t v c w z u r : M) (h : t * u = c * r) :
    g * (t * w * t⁻¹) = v * (c * z * c⁻¹) ↔ g * t * (w * u) = v * c * (z * r) := by
  have hl : g * (t * w * t⁻¹) * (c * r) = g * t * (w * u) := by rw [← h]; group
  have hr : v * (c * z * c⁻¹) * (c * r) = v * c * (z * r) := by group
  rw [← hl, ← hr, mul_left_inj]

/-- The comparison works even before knowing that the last index is selected. -/
private theorem descends_iff (i : D.Selected) (j : D.group.Index)
    (g : barSpec ℝ ⟶ (D.component i).G.X) :
    Descends (D.component i) (L i).θ (D.f.u i j) g ↔
      Descends (D.group.component D.base) D.twist (D.f.u D.base j)
        ((D.f.ψ D.base i).toFun (𝟙 _) g * (L i).t) := by
  unfold Descends
  apply forall_congr'
  intro σ
  rw [← ((D.f.ψ D.base i).toFun (𝟙 _)).injective.eq_iff, map_mul, map_mul,
    (L i).equivariant, Category.id_comp, D.gal_apply, D.project_comp i j σ,
    MonObj.mul_comp, MonObj.comp_mul]
  exact changeChart _ _ _ _ _ _ _ _ ((L i).desc σ)

private theorem shift_descent (i j : D.Selected) :
    Descends (D.component i) (L i).θ (D.f.u i j) (shift L i j) := by
  rw [descends_iff L i j, shift_one, inv_mul_cancel_right]
  exact (L j).desc

private theorem enumeration (i : D.Selected) (c : Cochain (D.component i))
    (hc : Frame.IsCocycle (D.component i) c) (hf : FixedImage (D.component i) (L i).θ c) :
    ∃! j, Frame.SameImage (D.component i) c (D.frame.u i j) := by
  obtain ⟨j, hj, hu⟩ := (D.group.isK D.f D.member).2 i.val c hc
  have hji : Frame.SameImage (D.component i) (D.f.u i j) c := by
    obtain ⟨b, hb⟩ := hj
    refine ⟨b⁻¹, fun σ => ?_⟩
    rw [hb, GrpObj.comp_inv]
    group
  obtain ⟨g, hg⟩ := fixedImage_iff.mp (fixedImage_of_same hji hf)
  have hs := fixedImage_iff.mpr ⟨_, (descends_iff L i j g).mp hg⟩
  exact ⟨⟨j, hs⟩, hj, fun k hk => Subtype.ext (hu k.val hk)⟩

theorem restrictFamily (D : PointedFamily) : Nonempty D.Restriction := by
  obtain ⟨L, hL⟩ := D.charts
  exact ⟨⟨D.base_fixed, fun i => (L i).θ, hL,
    ⟨shift L, intertwine L, shift_descent L, shift_comp L⟩, enumeration L⟩⟩

end PointedFamily

theorem kSpaceRestriction : KSpaceRestrictionStatement := PointedFamily.restrictFamily

theorem kSpaceExistenceReduction : KSpaceExistenceReductionStatement := by
  refine ⟨kSpaceRestriction, ?_⟩
  intro h G hG θ
  obtain ⟨H, i, hi⟩ := h G hG
  subst G
  obtain ⟨f, hf, _⟩ := H.isClass
  let D : PointedFamily := ⟨H, f, hf, i, θ⟩
  obtain ⟨R⟩ := kSpaceRestriction D
  exact ⟨R.toKSpace, R.base, rfl, R.origin⟩

end Langlands.Endoscopy.MW
