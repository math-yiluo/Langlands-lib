import Langlands.AbelianScheme.RationalTorsionExtension
import Langlands.CommutativeAlgebra.StrictDvrEtaleNeighbourhood
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! # Extending rational generic torsion points to a Néron model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped nonZeroDivisors

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.FiniteEtale
open RationalTorsionExtension NeronModelInfra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem finiteEtale_point_factorization {K L : Type u} [Field K] [Field L]
    [Algebra K L] {Y : Scheme.{u}} (q : Y ⟶ Spec (.of K)) [IsFinite q] [Etale q]
    (x : Spec (.of L) ⟶ Y) (hx : x ≫ q = Spec.algebraMap K L) :
    ∃ (E : IntermediateField K L), Module.Finite K E ∧ Algebra.IsSeparable K E ∧
      ∃ y : Spec (.of E) ⟶ Y, y ≫ q = Spec.algebraMap K E ∧
        Spec.algebraMap E L ≫ y = x := by
  let : IsAffine Y := isAffine_of_isAffineHom q
  let : Algebra K Γ(Y, ⊤) := coordinateAlgebra q
  let : Module.Finite K Γ(Y, ⊤) := RingHom.Finite.comp q.finite_appTop
    (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2)
  let : Algebra.Etale K Γ(Y, ⊤) := RingHom.Etale.stableUnderComposition
    (Scheme.ΓSpecIso (.of K)).inv.hom q.appTop.hom
    (RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv))
    (HasRingHomProperty.appTop (P := @Etale) q inferInstance)
  let φ := pointAlgHom q L x hx
  let : Module.Finite K φ.range := Module.Finite.of_surjective
    φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective
  let E := Algebra.IsAlgebraic.toIntermediateField φ.range
  let ψ : Γ(Y, ⊤) →ₐ[K] E := φ.rangeRestrict
  have hψ : Function.Surjective ψ := φ.rangeRestrict_surjective
  let : Module.Finite K E := Module.Finite.of_surjective ψ.toLinearMap hψ
  let : Algebra.FormallyUnramified K E := Algebra.FormallyUnramified.of_surjective ψ hψ
  let ψ' : Γ(Y, ⊤) ⟶ CommRingCat.of E := CommRingCat.ofHom ψ.toRingHom
  refine ⟨E, inferInstance, Algebra.FormallyUnramified.isSeparable K E,
    Spec.map ψ' ≫ Y.isoSpec.inv, ?_, ?_⟩
  · apply ext_of_isAffine
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of E)).hom).1
    rw [Scheme.Hom.comp_appTop, Category.assoc, specMap_isoSpec_inv_appTop, Spec.algebraMap,
      Scheme.ΓSpecIso_naturality]
    apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of K)).inv).1
    rw [Iso.inv_hom_id_assoc]
    ext r
    exact congrArg Subtype.val (ψ.commutes r)
  · apply ext_of_isAffine
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of L)).hom).1
    rw [Scheme.Hom.comp_appTop, Category.assoc, Spec.algebraMap, Scheme.ΓSpecIso_naturality,
      ← Category.assoc, specMap_isoSpec_inv_appTop]
    ext a
    rfl

/-- A rational point of a finite étale generic scheme mapping to a model with
the Néron mapping property extends over the uniformizer-preserving trait. -/
theorem exists_extend_neron_point_of_finiteEtale
    {V W K L : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Algebra V W] [IsLocalHom (algebraMap V W)]
    [Algebra.IsSeparable (ResidueField V) (ResidueField W)]
    [Field K] [Algebra V K] [IsFractionRing V K]
    [Field L] [Algebra V L] [Algebra W L] [IsFractionRing W L]
    [Algebra K L] [IsScalarTower V K L] [IsScalarTower V W L]
    (hmax : (maximalIdeal V).map (algebraMap V W) = maximalIdeal W)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of V)) (hf : NeronUniqueExtension V K f)
    (q : Y ⟶ Spec (.of K)) [IsFinite q] [Etale q]
    (j : Y ⟶ X) (hj : j ≫ f = q ≫ Spec.algebraMap V K)
    (x : Spec (.of L) ⟶ Y) (hx : x ≫ q = Spec.algebraMap K L) :
    ∃ y : SchemeHomOver (Spec.algebraMap V W) f,
      Spec.algebraMap W L ≫ y.1 = x ≫ j := by
  obtain ⟨E, hEfin, hEsep, xE, hxE, hres⟩ := finiteEtale_point_factorization q x hx
  let : Algebra V E := ((algebraMap K E).comp (algebraMap V K)).toAlgebra
  let : IsScalarTower V K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e : E →ₐ[V] L := E.val.restrictScalars V
  obtain ⟨S, _, _, _, hS, hTower, hLoc, i, hi⟩ :=
    Langlands.CommutativeAlgebra.exists_etale_fractionRing_factorization (K := K) hmax e
  let : IsScalarTower V S E := hTower
  let : IsLocalization (V⁰.map (algebraMap V S)) E := hLoc
  let t := Spec.algebraMap V S
  let b := specGenericFibreInclusion V K
  let a := Spec.algebraMap S E
  let c := Spec.algebraMap K E
  have hsm : Smooth t := by
    have : Etale t := (HasRingHomProperty.Spec_iff (P := @Etale)).2
      (RingHom.etale_algebraMap.mpr hS)
    infer_instance
  let hpb : IsPullback a c t b :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization
      (algebraMap V S) (algebraMap K E)
      ((IsScalarTower.algebraMap_eq V K E).symm.trans (IsScalarTower.algebraMap_eq V S E))
      V⁰)
  let uE : Spec (.of E) ⟶ pullback f b := pullback.lift (xE ≫ j) c (by
    simp only [Category.assoc, hj, reassoc_of% hxE, c, b, specGenericFibreInclusion_eq])
  let uK : SchemeHomOver (pullback.snd t b) (pullback.snd f b) :=
    ⟨hpb.isoPullback.inv ≫ uE, by simp [uE, c]⟩
  obtain ⟨y, hy⟩ := (hf _ t hsm).surjective uK
  have hrestriction : a ≫ y.1 = xE ≫ j := by
    have h := congrArg (fun z : SchemeHomOver (pullback.snd t b) (pullback.snd f b) =>
      hpb.isoPullback.hom ≫ z.1 ≫ pullback.fst f b) hy
    have hfst : (genericFibreRestrict V K f t y).1 ≫ pullback.fst f b =
        pullback.fst t b ≫ y.1 :=
      genericFibreRestrict_coe_comp_fst (R := V) (K := K) f t y
    change hpb.isoPullback.hom ≫ (genericFibreRestrict V K f t y).1 ≫
      pullback.fst f b = hpb.isoPullback.hom ≫ uK.1 ≫ pullback.fst f b at h
    rw [hfst, IsPullback.isoPullback_hom_fst_assoc] at h
    simpa only [Category.assoc, uK, Iso.hom_inv_id_assoc, uE, pullback.lift_fst] using h
  let si := Spec.map (CommRingCat.ofHom i.toRingHom)
  refine ⟨⟨si ≫ y.1, ?_⟩, ?_⟩
  · rw [Category.assoc, y.2]
    simp only [t, si, Spec.algebraMap, ← Spec.map_comp]
    exact congrArg (fun g : V →+* W => Spec.map (CommRingCat.ofHom g)) i.comp_algebraMap
  · rw [← Category.assoc]
    have he : Spec.algebraMap W L ≫ si = Spec.algebraMap E L ≫ a := by
      simp only [si, a, Spec.algebraMap, ← Spec.map_comp]
      exact congrArg (fun g : S →+* L => Spec.map (CommRingCat.ofHom g)) hi
    rw [he, Category.assoc, hrestriction, ← Category.assoc, hres]

end Langlands.AbelianScheme
