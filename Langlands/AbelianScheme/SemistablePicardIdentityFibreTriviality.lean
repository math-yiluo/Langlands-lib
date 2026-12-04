import Langlands.AbelianScheme.SemistableCurveFieldFibres
import Langlands.AbelianScheme.SemistablePicardZeroSeparatedStatement
import Langlands.AlgebraicGeometry.Picard.FieldPicardDegree

/-! # Trivializing a Picard identity class on a semistable fibre -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.Picard
open Langlands.SchemeModule

/-- A nonzero section of a field restriction of an actual Picard identity class
trivializes the restricted bundle on the semistable fibre. -/
theorem semistablePicardIdentityFibreTriviality {S X : Scheme.{u}} {f : X ⟶ S}
    (hf : IsSemistableCurve f) {A : Subfunctor (picardFunctor f).obj}
    (hA : IsPicardFibreIdentity f A) {U : Over S}
    (L : LineBundle (pullback f U.hom)) (hL : picardLineBundleClass f U L ∈ A.obj (op U))
    (K : Type u) [Field K] (k : Spec (.of K) ⟶ U.left)
    {Q : Over (Spec (.of K))}
    (r : ((restrictPresheaf (k ≫ U.hom)).obj (picardFunctor f).obj).RepresentableBy Q)
    (hQ : Smooth Q.hom)
    (s : GlobalSections ((Scheme.Modules.pullback (pullback.fst (pullback.snd f U.hom) k)).obj L.obj))
    (hs : s ≠ 0) :
    Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.snd f U.hom) k)).obj L.obj ≅
      SheafOfModules.unit (pullback (pullback.snd f U.hom) k).ringCatSheaf) := by
  have : IsProper f := hf.1
  let t := k ≫ U.hom
  let B := Over.mk (𝟙 (Spec (.of K)))
  let ψ : (Over.map t).obj B ⟶ U := Over.homMk k (by simp [t, B])
  let g := pullback.snd f U.hom
  let p := pullback.snd g k
  let q := pullback.fst g k
  let hsq : IsPullback (q ≫ pullback.fst f U.hom) p f t :=
    (IsPullback.of_hasPullback g k).paste_horiz (IsPullback.of_hasPullback f U.hom)
  let L' := (LineBundle.pullback q).obj L
  let e := picardFunctorIsoOfIsPullback hsq
  let r' := r.ofIso e
  let x := (picardFunctorGrp f).map ψ.op (picardLineBundleClass f U L)
  let v : B ⟶ Q := r.homEquiv.symm x
  let v₀ : B ⟶ Q := r.homEquiv.symm (1 : (picardFunctorGrp f).obj (op ((Over.map t).obj B)))
  let c : B.left := IsLocalRing.closedPoint K
  have hmem : v.left c ∈ connectedComponent (v₀.left c) := by
    have hx : x ∈ A.obj (op ((Over.map t).obj B)) := A.map ψ.op hL
    have hv : r.homEquiv v ∈ A.obj (op ((Over.map t).obj B)) :=
      (Equiv.apply_symm_apply _ _).symm ▸ hx
    exact (hA K t Q r hQ B v).mp hv ⟨c, rfl⟩
  have hmap : (pullbackIsoOfIsPullback hsq B).hom ≫ baseChangeMap f ψ =
      pullback.fst p (𝟙 _) ≫ q := by
    apply pullback.hom_ext
    · rw [Category.assoc, baseChangeMap_fst]
      exact (pullbackIsoOfIsPullback_hom_fst hsq B).trans (Category.assoc _ _ _).symm
    · rw [Category.assoc, baseChangeMap_snd]
      calc
        _ = pullback.snd p (𝟙 (Spec (.of K))) ≫ k :=
          (pullbackIsoOfIsPullback_hom_snd_assoc hsq B k)
        _ = (pullback.fst p (𝟙 _) ≫ p) ≫ k := by
          rw [pullback.condition, Category.assoc, Category.id_comp]
        _ = _ := by rw [Category.assoc, ← pullback.condition (f := g) (g := k), Category.assoc]
  have hx : e.hom.app (op B) x = fieldPicardClass p L' := by
    rw [show x = picardLineBundleClass f _ ((LineBundle.pullback (baseChangeMap f ψ)).obj L)
      from picardLineBundleClass_map f ψ L]
    change (picardFunctorIsoOfIsPullback hsq).hom.app (op B) ((toPicardFunctor f).app _
      ((LineBundle.pullback (baseChangeMap f ψ)).obj L).schemePic) = _
    rw [picardFunctorIsoOfIsPullback_hom_app_toPicardFunctor, fieldPicardClass]
    simp only [L', LineBundle.schemePic_pullback, ← Scheme.Pic.map_comp, hmap]
    rfl
  have h1 : e.hom.app (op B) (1 : (picardFunctorGrp f).obj (op ((Over.map t).obj B))) =
      (1 : (picardFunctorGrp p).obj (op B)) := picardBaseChangeHom_app_one hsq B
  have hv : r'.homEquiv v = fieldPicardClass p L' :=
    (congrArg (fun z => e.hom.app (op B) z) (Equiv.apply_symm_apply _ _)).trans hx
  have hv₀ : r'.homEquiv v₀ = (1 : (picardFunctorGrp p).obj (op B)) :=
    (congrArg (fun z => e.hom.app (op B) z) (Equiv.apply_symm_apply _ _)).trans h1
  have hDeg : HasZeroEulerRestriction p L' :=
    hasZeroEulerRestriction_of_picardIdentity p r' L' (by
      rw [← hv, ← hv₀, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hmem)
  obtain ⟨hRed, hConn, hDim⟩ := semistableCurve_fieldFibres hf K t
  let b := hsq.isoPullback.hom
  have : IsReduced (pullback g k : Scheme.{u}) := isReduced_of_isOpenImmersion b
  have : ConnectedSpace (pullback g k : Scheme.{u}) :=
    b.homeomorph.connectedSpace_iff.mpr hConn
  have hDim' : topologicalKrullDim (pullback g k : Scheme.{u}) ≤ 1 :=
    le_of_eq ((b.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans hDim)
  have hTop := trivializationOpen_eq_top_of_hasZeroEulerRestriction p hDim' L' hDeg s hs
  have := isIso_sectionHom_of_trivializationOpen_eq_top L'.obj s hTop
  exact ⟨(asIso (sectionHom L'.obj s)).symm⟩

end Langlands.AbelianScheme
