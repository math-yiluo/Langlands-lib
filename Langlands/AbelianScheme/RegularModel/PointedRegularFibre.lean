import Langlands.AbelianScheme.RegularModel.PicardTorsionSpecializationStatement
import Langlands.AlgebraicGeometry.DvrSmoothFibers
import Langlands.CommutativeAlgebra.RegularLocalFactorialTools
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FibreStalk

/-! # A pointed regular model has a regular rational point on its closed fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry in
private theorem modelClosedFibre_isPullback_closedPoint {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (x : X ⟶ Spec (.of R)) :
    IsPullback (modelClosedFibreι x)
      (modelClosedFibreHom x ≫ (closedPointResidueSpecIso R).hom)
      x ((Spec (.of R)).fromSpecResidueField (closedPoint R)) := by
  let S : Scheme := Spec (.of R)
  let s : S := closedPoint R
  let b := Spec.algebraMap R (ResidueField R)
  let e := closedPointResidueSpecIso R
  have he : e.hom ≫ S.fromSpecResidueField s = b :=
    closedPointResidueSpecIso_hom_fromSpecResidueField R
  have hbase : IsPullback b e.hom (𝟙 S) (S.fromSpecResidueField s) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id]; exact he.symm⟩
  have h := (IsPullback.of_hasPullback x b).paste_vert hbase
  rw [Category.comp_id] at h
  exact h

/-- The fibre formed using the quotient residue field agrees with the canonical
scheme fibre at the closed point. -/
def modelClosedFibreIsoFibre {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (x : X ⟶ Spec (.of R)) :
    modelClosedFibre x ≅ x.fiber (closedPoint R) :=
  (modelClosedFibre_isPullback_closedPoint x).isoPullback

@[reassoc]
theorem modelClosedFibreIsoFibre_hom_ι {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (x : X ⟶ Spec (.of R)) :
    (modelClosedFibreIsoFibre x).hom ≫ x.fiberι (closedPoint R) = modelClosedFibreι x :=
  (modelClosedFibre_isPullback_closedPoint x).isoPullback_hom_fst

private theorem regularQuotient_of_split_dvr {A B : CommRingCat.{u}}
    [IsDomain A] [IsDiscreteValuationRing A] [IsRegularLocalRing B]
    (f : A ⟶ B) (g : B ⟶ A) [IsLocalHom f.hom] [IsLocalHom g.hom]
    (h : f ≫ g = 𝟙 _) :
    IsRegularLocalRing (B ⧸ (maximalIdeal A).map f.hom) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπm : π ∈ maximalIdeal A := (mem_maximalIdeal _).mpr hπ.not_isUnit
  have hπ₂ : π ∉ maximalIdeal A ^ 2 := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨a, ha⟩
    have hunit : 1 = π * a := mul_left_cancel₀ hπ.ne_zero (by
      simpa [pow_two, mul_assoc] using ha)
    exact hπ.not_isUnit (isUnit_iff_dvd_one.mpr ⟨a, hunit⟩)
  have hfm : f π ∈ maximalIdeal B :=
    map_maximalIdeal_le f.hom (Ideal.mem_map_of_mem f.hom hπm)
  have hfm₂ : f π ∉ maximalIdeal B ^ 2 := by
    intro hf
    have hsub : ((maximalIdeal B).map g.hom) ^ 2 ≤ maximalIdeal A ^ 2 := by
      rw [pow_two, pow_two]
      exact Ideal.mul_mono (map_maximalIdeal_le g.hom) (map_maximalIdeal_le g.hom)
    have hmem : g (f π) ∈ (maximalIdeal B ^ 2).map g.hom :=
      Ideal.mem_map_of_mem g.hom hf
    rw [Ideal.map_pow] at hmem
    have heq : g (f π) = π :=
      congrArg (fun q : A ⟶ A ↦ q π) h
    exact hπ₂ (heq ▸ hsub hmem)
  rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  exact Langlands.CommutativeAlgebra.RegularLocalFactorial.isRegularLocalRing_quotient_span_singleton
    hfm hfm₂

private theorem regularFibreStalk_of_section {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{u}} [IsRegular X]
    (x : X ⟶ Spec (.of R)) (r : Spec (.of R) ⟶ X) (hr : r ≫ x = 𝟙 _) :
    let a := r (closedPoint R)
    IsRegularLocalRing ((x.fiber (x a)).presheaf.stalk (x.asFiber a)) := by
  intro a
  let S : Scheme := Spec (.of R)
  let s : S := closedPoint R
  let A := S.presheaf.stalk (x a)
  let B := X.presheaf.stalk a
  let D := S.presheaf.stalk s
  let f : A ⟶ B := x.stalkMap a
  let g : B ⟶ D := r.stalkMap s
  have hs : x a = s := congrArg (fun q : S ⟶ S ↦ q s) hr
  let e : A ≅ CommRingCat.of R :=
    S.presheaf.stalkCongr (.of_eq hs) ≪≫ stalkClosedPointIso (.of R)
  let : IsDomain A := e.commRingCatIsoToRingEquiv.injective.isDomain
    e.commRingCatIsoToRingEquiv.toRingHom
  let : IsDiscreteValuationRing A :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm.commRingCatIsoToRingEquiv
  let : IsRegularLocalRing B := IsRegular.isRegularLocalRing_stalk (X := X) a
  let : IsLocalHom f.hom := inferInstanceAs (IsLocalHom (x.stalkMap a).hom)
  let : IsLocalHom g.hom := inferInstanceAs (IsLocalHom (r.stalkMap s).hom)
  let : IsIso (f ≫ g) := by
    change IsIso (x.stalkMap (r s) ≫ r.stalkMap s)
    rw [← Scheme.Hom.stalkMap_comp,
      Scheme.Hom.stalkMap_congr_hom (r ≫ x) (𝟙 S) hr s, Scheme.Hom.stalkMap_id]
    change IsIso ((S.presheaf.stalkCongr (.of_eq hs)).hom ≫ (𝟙 D))
    infer_instance
  let g' := g ≫ inv (f ≫ g)
  let : IsLocalHom (inv (f ≫ g)).hom := isLocalHom_of_isIso _
  let : IsLocalHom g'.hom := CommRingCat.isLocalHom_comp g (inv (f ≫ g))
  have hgg' : f ≫ g' = 𝟙 _ := by
    simp [g', ← Category.assoc]
  let : IsRegularLocalRing (B ⧸ (maximalIdeal A).map f.hom) :=
    regularQuotient_of_split_dvr f g' hgg'
  exact IsRegularLocalRing.of_ringEquiv (quotientStalkEquivFiberStalk x a)

private theorem fibreStalk_regular_at_preimage {R : Type u} [CommRing R]
    {X : Scheme.{u}} (x : X ⟶ Spec (.of R)) {a : X} {s : Spec (.of R)}
    (h : x a = s) (y : x.fiber s) (hy : x.fiberι s y = a)
    (ha : IsRegularLocalRing ((x.fiber (x a)).presheaf.stalk (x.asFiber a))) :
    IsRegularLocalRing ((x.fiber s).presheaf.stalk y) := by
  subst s
  have heq : x.asFiber a = y := (x.fiberι _).isEmbedding.injective (by simpa using hy.symm)
  exact heq ▸ ha

open Langlands.AlgebraicGeometry in
/-- A rational point on the generic curve specializes to a rational point
whose local ring on the closed fibre is regular. -/
theorem exists_regular_rationalPoint_modelClosedFibre
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hmodel : IsRegularProperModel c x i)
    (hpoint : ∃ t : Spec (.of K) ⟶ C, t ≫ c = 𝟙 _) :
    ∃ r : Spec (.of (ResidueField R)) ⟶ modelClosedFibre x,
      r ≫ modelClosedFibreHom x = 𝟙 _ ∧
      IsRegularLocalRing ((modelClosedFibre x).presheaf.stalk (r (closedPoint (ResidueField R)))) := by
  obtain ⟨t, ht⟩ := hpoint
  obtain ⟨hregular, hproper, _, hpb⟩ := hmodel
  let : IsRegular X := hregular
  have hval : ValuativeCriterion.Existence x := by
    rw [IsProper.eq_valuativeCriterion] at hproper
    exact hproper.1.1.1.existence
  let S : Scheme := Spec (.of R)
  let s : S := closedPoint R
  let k := ResidueField R
  let b := Spec.algebraMap R k
  let v : ValuativeCommSq x :=
    { R := R, K := K, i₁ := t ≫ i, i₂ := 𝟙 _,
      commSq := ⟨by
        change (t ≫ i) ≫ x = Spec.algebraMap R K ≫ 𝟙 _
        rw [Category.assoc, hpb.w, ← Category.assoc, ht, Category.id_comp, Category.comp_id]⟩ }
  obtain ⟨⟨l⟩⟩ := hval v
  let ρ := l.l
  have hρ : ρ ≫ x = 𝟙 S := l.fac_right
  let Y := modelClosedFibre x
  let q := modelClosedFibreHom x
  let r : Spec (.of k) ⟶ Y := pullback.lift (b ≫ ρ) (𝟙 _) (by
    rw [Category.assoc, hρ, Category.comp_id, Category.id_comp])
  have hr : r ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  refine ⟨r, hr, ?_⟩
  let y := r (closedPoint k)
  let a := ρ s
  let e := closedPointResidueSpecIso R
  have he : e.hom ≫ S.fromSpecResidueField s = b :=
    closedPointResidueSpecIso_hom_fromSpecResidueField R
  let iso : Y ≅ x.fiber s := modelClosedFibreIsoFibre x
  have hiso : iso.hom ≫ x.fiberι s = modelClosedFibreι x := modelClosedFibreIsoFibre_hom_ι x
  have hb : b (closedPoint k) = s :=
    (congrArg (fun q : Spec (.of k) ⟶ S ↦ q (closedPoint k)) he.symm).trans
      (S.fromSpecResidueField_apply s _)
  have hy : x.fiberι s (iso.hom y) = a := by
    rw [← Scheme.Hom.comp_apply, hiso]
    change ((r ≫ modelClosedFibreι x) (closedPoint k)) = a
    rw [show r ≫ modelClosedFibreι x = b ≫ ρ from pullback.lift_fst _ _ _]
    exact congrArg ρ hb
  have ha : x a = s := congrArg (fun q : S ⟶ S ↦ q s) hρ
  let : IsRegularLocalRing ((x.fiber s).presheaf.stalk (iso.hom y)) :=
    fibreStalk_regular_at_preimage x ha (iso.hom y) hy (regularFibreStalk_of_section x ρ hρ)
  let : IsIso (iso.hom.stalkMap y) := inferInstance
  exact IsRegularLocalRing.of_ringEquiv (asIso (iso.hom.stalkMap y)).commRingCatIsoToRingEquiv

end Langlands.AbelianScheme
