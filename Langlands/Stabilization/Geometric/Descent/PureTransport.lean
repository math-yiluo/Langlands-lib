import Langlands.Stabilization.Geometric.Descent.PureFamilyLocalization
import Langlands.GroupScheme.CocycleTorsor
import Langlands.GroupScheme.Reductive.AlmostAllPlacesTorsorPoints

/-! # The parameter scheme for a change of pure representatives -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy.MW
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

universe u

variable {F : Type u} [Field F] [CharZero F] {A : Component F} {p q : Cochain A}

/-- A scheme of changes from `p` to `q`, trivialized over the algebraic closure.
The coordinate lies in the simply connected group of the reference component. -/
structure Transport (p q : Cochain A) where
  X : Over (Spec (CommRingCat.of F))
  affine : IsAffine X.left
  smooth : Smooth X.hom
  connected : GeometricallyConnected X.hom
  coord : ∀ {T : Over (Spec (CommRingCat.of F))} (_a : T ⟶ barSpec F),
    (T ⟶ X) ≃ (T ⟶ A.sc.X)
  natural : ∀ {T T' : Over (Spec (CommRingCat.of F))} (t : T' ⟶ T)
    (a : T ⟶ barSpec F) (x : T ⟶ X), coord (t ≫ a) (t ≫ x) = t ≫ coord a x
  transition : ∀ (σ : Field.absoluteGaloisGroup F)
    {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (x : T ⟶ X),
    coord a x * (a ≫ p σ) = (a ≫ q σ) * coord (a ≫ galArrow σ) x

namespace Transport

variable (C : PureChart A p) (D : PureChart A q)

private theorem relative_cocycle (hp : Frame.IsCocycle A p) (hq : Frame.IsCocycle A q) :
    Frame.IsCocycle D.B (D.relative C) := by
  apply (D.translate_cocycle_iff _ hq (D.relative_lc C hq hp)).mp
  rw [PureChart.translate_relative]
  exact hp

section

variable {X : Over (Spec (CommRingCat.of F))} [ModObj D.B.sc.X X]
    (h : IsIso (ModObj.leftSMul D.B.sc.X X)) (u : barSpec F ⟶ X)
    {T : Over (Spec (CommRingCat.of F))}

private def trivialization (a : T ⟶ barSpec F) : (T ⟶ X) ≃ (T ⟶ D.B.sc.X) where
  toFun x := torsorDiff h (a ≫ u) x
  invFun m := m • (a ≫ u)
  left_inv x := torsorDiff_smul h _ x
  right_inv _ := (eq_torsorDiff h rfl).symm

private theorem trivialization_natural {T' : Over (Spec (CommRingCat.of F))}
    (t : T' ⟶ T) (a : T ⟶ barSpec F) (x : T ⟶ X) :
    trivialization D h u (t ≫ a) (t ≫ x) = t ≫ trivialization D h u a x := by
  symm
  apply eq_torsorDiff h
  rw [Category.assoc, ← ModObj.comp_smul]
  exact congrArg (t ≫ ·) (torsorDiff_smul h _ x)

private theorem trivialization_gal (σ : Field.absoluteGaloisGroup F)
    (hu : D.relative C σ • (galArrow σ ≫ u) = u) (a : T ⟶ barSpec F) (x : T ⟶ X) :
    trivialization D h u (a ≫ galArrow σ) x =
      trivialization D h u a x * (a ≫ D.relative C σ) := by
  symm
  apply eq_torsorDiff h
  rw [mul_smul, Category.assoc, ← ModObj.comp_smul, hu]
  exact torsorDiff_smul h _ x

private theorem transition_aux (σ : Field.absoluteGaloisGroup F)
    (hu : D.relative C σ • (galArrow σ ≫ u) = u) (a : T ⟶ barSpec F) (x : T ⟶ X) :
    D.s.toFun a (trivialization D h u a x) * (a ≫ p σ) =
      (a ≫ q σ) * D.s.toFun (a ≫ galArrow σ) (trivialization D h u (a ≫ galArrow σ) x) := by
  have hr := D.s.naturality a (𝟙 _) (D.relative C σ)
  rw [Category.comp_id, PureChart.relative_apply, MonObj.comp_mul, GrpObj.comp_inv] at hr
  have hg := D.innerSC σ a (trivialization D h u (a ≫ galArrow σ) x)
  rw [trivialization_gal C D h u σ hu a x, map_mul, hr] at hg
  rw [MulAut.conj_apply] at hg
  rw [trivialization_gal C D h u σ hu a x]
  exact mul_right_cancel (show _ * (a ≫ q σ)⁻¹ = _ * (a ≫ q σ)⁻¹ by
    simpa only [mul_assoc] using hg)

end

/-- The torsor of the relative cocycle provides the required parameter scheme. -/
theorem nonempty (hp : Frame.IsCocycle A p) (hq : Frame.IsCocycle A q)
    (C : PureChart A p) (D : PureChart A q) : Nonempty (Transport p q) := by
  obtain ⟨E, _, _, ξ, hξ⟩ := finiteCocycle _ (relative_cocycle C D hp hq)
  let r := ξ.refine (GaloisCocycle.coverMap F E (AlgebraicClosure F))
  have hG := D.B.cover.isSimplyConnected.isSemisimple.isConnectedReductive
  let : IsAffineHom D.B.sc.X.hom := hG.isAffineHom
  let : ConnectedSpace D.B.sc.X.left := hG.connectedSpace
  let : Smooth D.B.sc.X.hom := hG.smooth
  let : GeometricallyConnected D.B.sc.X.hom := D.B.sc.geometricallyConnected_of_connected
  let : Surjective (GaloisCocycle.cover F (AlgebraicClosure F)).hom :=
    (fieldExtension_fpqc F (AlgebraicClosure F)).1
  let X := CocycleTorsor.torsor r
  let : ModObj D.B.sc.X X := CocycleTorsor.modObj r
  let h := CocycleTorsor.isIso_leftSMul r
  let u := CocycleTorsor.point r
  refine ⟨⟨X, inferInstance, CocycleTorsor.smooth_hom r,
    AlmostAllPlacesTorsorPoints.geometricallyConnected_of_isIso_leftSMul D.B.sc X
      (CocycleTorsor.surjective_hom r) h,
    fun a => (trivialization D h u a).trans (D.s.toFun a).toEquiv, ?_, ?_⟩⟩
  · intro T T' t a x
    change D.s.toFun (t ≫ a) (trivialization D h u (t ≫ a) (t ≫ x)) = _
    rw [trivialization_natural, D.s.naturality]
    rfl
  · intro σ T a x
    apply transition_aux C D h u σ _ a x
    rw [← hξ]
    exact (CocycleTorsor.toFun_smul_point r (𝟙 _) (galArrow σ)).trans (Category.id_comp _)

end Transport
end Langlands.Stabilization.Geometric.Descent.PureFamily
