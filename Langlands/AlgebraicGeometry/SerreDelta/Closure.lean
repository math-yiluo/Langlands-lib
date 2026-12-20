import Langlands.AlgebraicGeometry.NormalizationModuliProof
import Langlands.AlgebraicGeometry.NativeFiniteFlatRankComparisonProof
import Langlands.AlgebraicGeometry.Picard.GenericSectionSchematicClosure
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Schematic closure of a numerator over a valuation ring -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.SerreDelta
open NormalizationModuli Scheme.IdealSheafData

variable {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {X Y : Scheme.{u}}

private theorem flat_of_dense (f : Y ⟶ Spec (CommRingCat.of R)) [IsFinite f]
    (τ : X ⟶ Y) [QuasiCompact τ] [IsSchemeTheoreticallyDominant τ]
    (g : X ⟶ Spec (CommRingCat.of K)) (e : τ ≫ f = g ≫ Spec.algebraMap R K) : Flat f := by
  have : IsAffine Y := isAffine_of_isAffineHom f
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat)]
  let i := Scheme.ΓSpecIso (CommRingCat.of R)
  let j := Scheme.ΓSpecIso (CommRingCat.of K)
  let φ := i.inv ≫ f.appTop
  have he : φ ≫ τ.appTop = CommRingCat.ofHom (algebraMap R K) ≫ j.inv ≫ g.appTop := by
    dsimp only [φ]
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, e,
      Scheme.Hom.comp_appTop, ← Category.assoc]
    exact congrArg (· ≫ g.appTop) (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap R K))).symm
  suffices hφ : φ.hom.Flat by
    have eq : f.appTop = i.hom ≫ φ := by simp [φ]
    rw [eq]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso i.hom)) hφ
  let := φ.hom.toAlgebra
  change Module.Flat R Γ(Y, ⊤)
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  intro b hb
  obtain ⟨⟨r, hr⟩, hrb⟩ := (Submodule.mem_torsion_iff b).mp hb
  have hu : IsUnit (τ.appTop (φ r)) := by
    rw [← CommRingCat.comp_apply, he, CommRingCat.comp_apply]
    exact (IsLocalization.map_units K (⟨r, hr⟩ : nonZeroDivisors R)).map _
  have hz : φ r * b = 0 := (Algebra.smul_def r b).symm.trans hrb
  rw [Submodule.mem_bot]
  apply (show Function.Injective τ.appTop from τ.app_injective ⊤)
  rw [map_zero, ← hu.mul_right_eq_zero, ← map_mul, hz, map_zero]

private theorem dense_generic (R K : Type u) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] : IsSchemeTheoreticallyDominant (Spec.algebraMap R K) := by
  let t := Spec.algebraMap R K
  have hi : Function.Injective t.appTop := by
    let e := Scheme.ΓSpecIso (CommRingCat.of R)
    let j := Scheme.ΓSpecIso (CommRingCat.of K)
    have hi : Function.Injective (e.inv ≫ t.appTop) := by
      rw [show e.inv ≫ t.appTop = CommRingCat.ofHom (algebraMap R K) ≫ j.inv from
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R K))).symm]
      exact (ConcreteCategory.bijective_of_isIso j.inv).1.comp (IsFractionRing.injective R K)
    exact Function.Injective.of_comp_right hi (ConcreteCategory.bijective_of_isIso e.inv).2
  refine ⟨Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  simpa [t.ker_apply ⟨⊤, isAffineOpen_top _⟩, ← RingHom.injective_iff_ker_eq_bot] using hi

omit [ValuationRing R] in
private theorem map_generic {p : Y ⟶ Spec (CommRingCat.of R)}
    {q : X ⟶ Spec (CommRingCat.of K)} {i : X ⟶ Y}
    (sq : IsPullback i q p (Spec.algebraMap R K)) (L : Y.IdealSheafData)
    [Flat (L.subschemeι ≫ p)] : (L.comap i).map i = L := by
  have hs := L.isPullback_comap i
  have hd := dense_generic R K
  have hr := IsSchemeTheoreticallyDominant.of_isPullback (hs.flip.paste_vert sq).flip
  rw [Scheme.IdealSheafData.map, hs.w, Scheme.Hom.ker_comp, Scheme.Hom.ker_eq_bot, map_bot, ker_subschemeι]

/-- A numerator on the generic fibre extends to a flat numerator over the valuation ring. -/
theorem extend_numerator {p : Y ⟶ Spec (CommRingCat.of R)}
    {q : X ⟶ Spec (CommRingCat.of K)} {i : X ⟶ Y}
    (sq : IsPullback i q p (Spec.algebraMap R K)) {J : Y.IdealSheafData}
    (hJ : IsFiniteRelativeDivisor p J) {H : X.IdealSheafData}
    (hH : IsNumeratorIdeal (J.comap i) H) :
    ∃ I : Y.IdealSheafData, IsFlatNumeratorIdeal p J I ∧ I.comap i = H := by
  have hepi : Epi (CommRingCat.ofHom (algebraMap R K)) := IsLocalization.epi (nonZeroDivisors R) K
  have : Mono (Spec.algebraMap R K) :=
    inferInstanceAs (Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap R K)).op))
  have : Flat (Spec.algebraMap R K) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors R)))
  have : Mono i := sq.mono_fst_of_mono
  have : Flat i := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have : QuasiCompact i := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  let I := H.map i
  have hi : I.comap i = H := comap_map i H
  have hle : J ≤ I := le_map_iff_comap_le.mpr hH.2.1
  have hfin : IsFinite (I.subschemeι ≫ p) := hJ.finite_of_le hle
  let w := H.subschemeι ≫ i
  have := toImage_schemeTheoreticallyDominant w
  have hflat : Flat (I.subschemeι ≫ p) := by
    apply flat_of_dense _ w.toImage (H.subschemeι ≫ q)
    change w.toImage ≫ w.imageι ≫ p = _
    rw [Scheme.Hom.toImage_imageι_assoc]
    simp only [w, Category.assoc, sq.w]
  refine ⟨I, ⟨⟨hJ.1.1, hle, ?_⟩, hJ.1.2, hflat⟩, hi⟩
  have : Flat ((J * I).subschemeι ≫ p) := flat_product hJ.1
  rw [← map_generic sq (J * I), le_map_iff_comap_le, comap_pow, comap_mul, hi]
  exact hH.2.2

open IsLocalRing

/-- Realize a specialization over a valuation subring of the general point field,
allowing a common overfield for the two presentations of the special point. -/
theorem valuation_bridge {A : Scheme.{u}} {L : Type u} [Field L]
    {a : Spec (CommRingCat.of K) ⟶ A} {b : Spec (CommRingCat.of L) ⟶ A}
    (h : a (closedPoint K) ⤳ b (closedPoint L)) :
    ∃ (V : ValuationSubring K) (c : Spec (CommRingCat.of V) ⟶ A),
      Spec.algebraMap V K ≫ c = a ∧
      ∃ (F : Type u) (_ : Field F) (r : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of V))
        (s : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of L)), r ≫ c = s ≫ b := by
  let y := b (closedPoint L)
  let φ : A.presheaf.stalk y ⟶ CommRingCat.of K :=
    A.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo a
  obtain ⟨V, hV, hlocal⟩ := exists_factor_valuationRing φ.hom
  let ψ : A.presheaf.stalk y ⟶ CommRingCat.of V := CommRingCat.ofHom (φ.hom.codRestrict _ hV)
  let c := Spec.map ψ ≫ A.fromSpecStalk y
  refine ⟨V, c, ?_, ?_⟩
  · calc
      _ = Spec.map φ ≫ A.fromSpecStalk y := by
        dsimp only [c, Spec.algebraMap]
        rw [← Spec.map_comp_assoc]
        rfl
      _ = a := by
        dsimp only [φ]
        rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk h,
          Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  · have hc : c (closedPoint V) = b (closedPoint L) := by
      have hψ : Spec.map ψ (closedPoint V) = closedPoint (A.presheaf.stalk y) :=
        comap_closedPoint (S := V) (φ.hom.codRestrict V.toSubring hV)
      rw [show c = Spec.map ψ ≫ A.fromSpecStalk y from rfl, Scheme.Hom.comp_apply, hψ,
        Scheme.fromSpecStalk_closedPoint]
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := b)
      (closedPoint V) (closedPoint L) hc
    let t := (pullback c b).fromSpecResidueField z
    exact ⟨(pullback c b).residueField z, inferInstance, t ≫ pullback.fst c b,
      t ≫ pullback.snd c b, by simp only [Category.assoc, pullback.condition]⟩

end Langlands.AlgebraicGeometry.SerreDelta
