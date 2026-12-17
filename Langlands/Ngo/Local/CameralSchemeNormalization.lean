import Langlands.AlgebraicGeometry.CurveNormalizationProof
import Langlands.CommutativeAlgebra.NormalizedCover.Proof
import Langlands.Ngo.Local.CameralNormalization.Proof
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChangeBirational.Basic
import StacksFrontier.AlgebraicGeometry.NormalizationBirational.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Langlands.AlgebraicGeometry
open Langlands.CommutativeAlgebra
open scoped TensorProduct nonZeroDivisors

universe u v z

namespace Langlands.Ngo.Local

private theorem spec_integralClosure {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [_root_.IsReduced A] [Algebra A B] [Module.Finite A B]
    (e : B ≃ₐ[A] integralClosure A (FractionRing A)) :
    IsCurveNormalization (Spec.algebraMap A B) := by
  let X := Spec (.of A)
  let hX := finite_irreducibleComponents_of_isCompact X
  let ν := X.stacksNormalization hX
  let N := integralClosure A (FractionRing A)
  let i : Spec (.of B) ≅ Spec (.of N) := Scheme.Spec.mapIso e.toCommRingCatIso.symm.op
  have hi : i.hom ≫ Spec.algebraMap A N = Spec.algebraMap A B := by
    change Spec.map e.toCommRingCatIso.inv ≫ Spec.algebraMap A N = _
    rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext a
    exact e.symm.commutes a
  let j := preimageNormalizationIsoSpecIntegralClosure hX ⊤ X.topIso.symm
  have hj : j.hom ≫ Spec.algebraMap A N = (ν ⁻¹ᵁ ⊤).ι ≫ ν := by
    rw [← morphismRestrict_ι]
    exact preimageNormalizationIsoSpecIntegralClosure_hom_comp hX ⊤ X.topIso.symm
  let k : Spec (.of B) ≅ X.normalizationScheme hX :=
    i ≪≫ j.symm ≪≫ (X.normalizationScheme hX).topIso
  have hk : k.hom ≫ ν = Spec.algebraMap A B := by
    change (i.hom ≫ j.inv ≫ (ν ⁻¹ᵁ ⊤).ι) ≫ ν = _
    rw [Category.assoc, Category.assoc, ← hj, Iso.inv_hom_id_assoc, hi]
  have : IsNormal (X.normalizationScheme hX) := X.isNormal_normalizationScheme hX
  apply (isCurveNormalization_iff _).mpr
  refine ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance),
    isNormal_of_iso k, ?_⟩
  rw [← hk]
  exact (isBirational_of_iso k).comp (X.isBirational_normalization hX)

private theorem spec_pullback (R F C : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing C] [Algebra R C] [Module.Finite R C] [Module.Free R C]
    [Algebra.Etale F (F ⊗[R] C)] :
    _root_.IsReduced C ∧ IsCurveNormalization (Spec.map
      (CommRingCat.ofHom (NormalizedCover.pullback R F C).toRingHom)) := by
  let Q := F ⊗[R] C
  let N := NormalizedCover.algebra R F C
  let : Algebra C Q := Algebra.TensorProduct.rightAlgebra
  obtain ⟨hQ, hN, -, -, hfin, -⟩ := NormalizedCover.normalization R F C
  have : _root_.IsReduced Q := by
    obtain ⟨I, _, L, _, _, e, -⟩ := (Algebra.Etale.iff_exists_algEquiv_prod F Q).mp inferInstance
    exact isReduced_of_injective e e.injective
  have hred : _root_.IsReduced C :=
    isReduced_of_injective (algebraMap C Q) (IsFractionRing.injective C Q)
  let : Algebra C N := (NormalizedCover.pullback R F C).toRingHom.toAlgebra
  have : IsScalarTower C N Q := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R C N := .of_algebraMap_eq fun r =>
    ((NormalizedCover.pullback R F C).commutes r).symm
  have : IsNoetherianRing C := isNoetherian_of_tower R inferInstance
  have : Module.Finite C N := Module.Finite.of_restrictScalars_finite R _ _
  let e : N ≃ₐ[C] integralClosure C (FractionRing C) :=
    (IsIntegralClosure.equiv C N Q (integralClosure C Q)).trans
      (IsLocalization.algEquiv C⁰ Q (FractionRing C)).mapIntegralClosure
  exact ⟨hred, spec_integralClosure e⟩

/-- The normalized algebra of a generically regular arc presents the normalization
of its cameral cover as a scheme, including all components. -/
theorem cameralSchemeNormalization {K : Type u} [Field K] [IsAlgClosed K]
    {ι : Type v} [Finite ι] {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {P : RootDatum ι X Y} [P.IsReduced] (b : P.Base) (hk : GoodCharacteristic K b)
    (a : toralInvariants K P →ₐ[K] PowerSeries K) (ha : a (rootDiscriminant K P) ≠ 0)
    [Module.Finite (PowerSeries K) (cameralAlgebra a)] :
    _root_.IsReduced (cameralAlgebra a) ∧
      IsCurveNormalization (Spec.map (CommRingCat.ofHom (normalizationMap a).toRingHom)) := by
  obtain ⟨hfin, hfree, -, het, -⟩ := CameralNormalization.cameralNormalization K ι X Y P b hk a ha
  exact @spec_pullback (PowerSeries K) (LaurentSeries K) (cameralAlgebra a)
    _ _ _ _ _ _ _ _ hfin hfree het

set_option maxHeartbeats 800000 in
/-- The unique comparison with any other normalization intertwines every lift
of each Weyl translation with the action on the normalized cameral algebra. -/
theorem cameralSchemeNormalization_iso {K : Type u} [Field K] [IsAlgClosed K]
    {ι : Type v} [Finite ι] {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {P : RootDatum ι X Y} [P.IsReduced] (b : P.Base) (hk : GoodCharacteristic K b)
    (a : toralInvariants K P →ₐ[K] PowerSeries K) (ha : a (rootDiscriminant K P) ≠ 0)
    [Module.Finite (PowerSeries K) (cameralAlgebra a)]
    {Z : Scheme.{u}} {ξ : Z ⟶ Spec (.of (cameralAlgebra a))} (hξ : IsCurveNormalization ξ) :
    let ν := Spec.map (CommRingCat.ofHom (normalizationMap a).toRingHom)
    ∃ e : Z ≅ Spec (.of (normalizedCameral a)), e.hom ≫ ν = ξ ∧
      (∀ e' : Z ≅ Spec (.of (normalizedCameral a)), e'.hom ≫ ν = ξ → e' = e) ∧
      ∀ (w : P.weylGroup) (g : Z ⟶ Z),
        g ≫ ξ = ξ ≫ Spec.map (CommRingCat.ofHom (cameralAction a w⁻¹).toRingHom) →
        g ≫ e.hom = e.hom ≫ Spec.map (CommRingCat.ofHom (normalizedAction a w⁻¹).toRingHom) := by
  intro ν
  obtain ⟨hred, hν⟩ := cameralSchemeNormalization b hk a ha
  have : IsNoetherianRing (cameralAlgebra a) := isNoetherian_of_tower (PowerSeries K) inferInstance
  obtain ⟨e, he, hu⟩ := hξ.existsUnique_iso hν
  refine ⟨e, he, hu, ?_⟩
  intro w g hg
  have : IsNormal Z := hξ.2.1
  let f (v : P.weylGroup) := Spec.map (CommRingCat.ofHom (cameralAction a v).toRingHom)
  have hm (v t : P.weylGroup) (hvt : v * t = 1) : f v ≫ f t = 𝟙 _ := by
    unfold f
    rw [← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (cameralAction a v * cameralAction a t).toRingHom) = _
    rw [← map_mul, hvt, map_one]
    exact Spec.map_id _
  let i : Spec (.of (cameralAlgebra a)) ≅ Spec (.of (cameralAlgebra a)) :=
    ⟨f w⁻¹, f w, hm _ _ (inv_mul_cancel w), hm _ _ (mul_inv_cancel w)⟩
  have hb := hξ.isBirational.comp (isBirational_of_iso i)
  have hc : Spec.map (CommRingCat.ofHom (normalizedAction a w⁻¹).toRingHom) ≫ ν =
      ν ≫ f w⁻¹ := by
    unfold ν f
    refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ?_).trans (Spec.map_comp _ _))
    ext t : 2
    exact normalizedAction_map a w⁻¹ t
  refine (hν.existsUnique_lift (ξ ≫ f w⁻¹) (fun η => hb.bijOn.mapsTo η.2)).unique ?_ ?_
  · rw [Category.assoc, he, hg]
  · rw [Category.assoc, hc, ← Category.assoc, he]

end Langlands.Ngo.Local
