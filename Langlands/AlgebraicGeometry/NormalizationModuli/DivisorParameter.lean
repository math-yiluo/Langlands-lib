import Langlands.AlgebraicGeometry.NormalizationModuli.CompactParameter
import Langlands.AlgebraicGeometry.FlatEquivalenceRelation.Classifier
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Ambient ideals for a parameter of closed subschemes -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Scheme.IdealSheafData FiniteFlatSubschemeParameter

variable {S : Scheme.{u}} {X Y P T : Over S}

/-- A parameter for flat closed subschemes of the family cut out by `J`,
expressed by their ideals in the ambient family. -/
structure DivisorParameter (X : Over S) (J : X.left.IdealSheafData) where
  base : Over S
  separated : IsSeparated base.hom
  lfp : LocallyOfFinitePresentation base.hom
  qc : QuasiCompact base.hom
  ideal : (pullback X.hom base.hom).IdealSheafData
  le : J.comap (pullback.fst X.hom base.hom) ≤ ideal
  flat : Flat (ideal.subschemeι ≫ pullback.snd X.hom base.hom)
  fp : LocallyOfFinitePresentation (ideal.subschemeι ≫ pullback.snd X.hom base.hom)
  classifies : ∀ (T : Over S) (I : (pullback X.hom T.hom).IdealSheafData),
    J.comap (pullback.fst X.hom T.hom) ≤ I → Flat (I.subschemeι ≫ pullback.snd X.hom T.hom) →
    LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd X.hom T.hom) →
    ∃! g : T ⟶ base, ideal.comap (testMap X g) = I

lemma map_subschemeι_iff {Z W B : Scheme.{u}} (k : Z ⟶ W) [IsClosedImmersion k]
    (L : Z.IdealSheafData) (p : W ⟶ B) :
    Flat ((L.map k).subschemeι ≫ p) ∧ LocallyOfFinitePresentation ((L.map k).subschemeι ≫ p) ↔
      Flat (L.subschemeι ≫ k ≫ p) ∧ LocallyOfFinitePresentation (L.subschemeι ≫ k ≫ p) := by
  change Flat ((L.subschemeι ≫ k).imageι ≫ p) ∧
    LocallyOfFinitePresentation ((L.subschemeι ≫ k).imageι ≫ p) ↔ _
  have he : (L.subschemeι ≫ k).toImage ≫ (L.subschemeι ≫ k).imageι ≫ p = L.subschemeι ≫ k ≫ p := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc]
  rw [← he]
  constructor
  · rintro ⟨hf, hp⟩
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hf, hp⟩
    rw [← IsIso.inv_hom_id_assoc (L.subschemeι ≫ k).toImage ((L.subschemeι ≫ k).imageι ≫ p)]
    exact ⟨inferInstance, inferInstance⟩

lemma map_comap_closed {Z W : Scheme.{u}} (k : Z ⟶ W) [IsClosedImmersion k]
    {I : W.IdealSheafData} (h : k.ker ≤ I) : (I.comap k).map k = I := by
  obtain ⟨l, hl⟩ := (FlatEquivalenceRelation.ker_le_ker_iff_exists k I.subschemeι).mp
    (by rw [ker_subschemeι]; exact h)
  have : IsClosedImmersion (l ≫ k) := hl.symm ▸ inferInstanceAs (IsClosedImmersion I.subschemeι)
  have he : l.ker.map k = I := by rw [map_ker, hl, ker_subschemeι]
  have : IsClosedImmersion l := IsClosedImmersion.of_comp l k
  rw [← he, comap_map_of_isClosedImmersion]

/-- The ambient map on a test scheme. -/
def onTest (i : Y ⟶ X) (T : Over S) : pullback Y.hom T.hom ⟶ pullback X.hom T.hom :=
  ((Over.pullback T.hom).map i).left

@[reassoc (attr := simp)]
lemma onTest_fst (i : Y ⟶ X) (T : Over S) :
    onTest i T ≫ pullback.fst X.hom T.hom = pullback.fst Y.hom T.hom ≫ i.left := by
  simp only [onTest, Over.pullback_map_left, pullback.lift_fst]

@[reassoc (attr := simp)]
lemma onTest_snd (i : Y ⟶ X) (T : Over S) :
    onTest i T ≫ pullback.snd X.hom T.hom = pullback.snd Y.hom T.hom := by
  simp only [onTest, Over.pullback_map_left, pullback.lift_snd]

lemma onTest_isPullback (i : Y ⟶ X) (T : Over S) :
    IsPullback (onTest i T) (pullback.fst Y.hom T.hom) (pullback.fst X.hom T.hom) i.left := by
  have ho : IsPullback (pullback.fst Y.hom T.hom) (onTest i T ≫ pullback.snd X.hom T.hom)
      (i.left ≫ X.hom) T.hom := by
    rw [onTest_snd, Over.w]
    exact IsPullback.of_hasPullback _ _
  exact (ho.of_bot (onTest_fst i T).symm (IsPullback.of_hasPullback X.hom T.hom)).flip

instance (i : Y ⟶ X) [IsClosedImmersion i.left] (T : Over S) : IsClosedImmersion (onTest i T) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (onTest_isPullback i T).flip inferInstance

lemma onTest_ker (i : Y ⟶ X) [IsClosedImmersion i.left] (T : Over S) :
    (onTest i T).ker = i.left.ker.comap (pullback.fst X.hom T.hom) :=
  HilbertSchemeUniversalFamily.ker_eq_comap_of_isPullback (onTest_isPullback i T)

lemma onTest_testMap (i : Y ⟶ X) (g : T ⟶ P) :
    onTest i T ≫ testMap X g = testMap Y g ≫ onTest i P := by
  apply pullback.hom_ext <;> simp only [Category.assoc, onTest_snd, onTest_fst,
    testMap_snd, testMap_fst, onTest_snd_assoc, testMap_fst_assoc]

lemma map_testMap (i : Y ⟶ X) [IsClosedImmersion i.left] (g : T ⟶ P)
    (L : (pullback Y.hom P.hom).IdealSheafData) {I : (pullback X.hom T.hom).IdealSheafData}
    (hI : i.left.ker.comap (pullback.fst X.hom T.hom) ≤ I) :
    (L.map (onTest i P)).comap (testMap X g) = I ↔ L.comap (testMap Y g) = I.comap (onTest i T) := by
  have he : ((L.map (onTest i P)).comap (testMap X g)).comap (onTest i T) =
      L.comap (testMap Y g) := by
    rw [← comap_comp, onTest_testMap, comap_comp, comap_map_of_isClosedImmersion]
  rw [← he]
  constructor
  · exact fun h => congrArg (comap · _) h
  · intro h
    have hl : (onTest i T).ker ≤ (L.map (onTest i P)).comap (testMap X g) := by
      have hk : (onTest i P).ker ≤ L.map (onTest i P) := Scheme.Hom.le_ker_comp _ _
      have H := comap_mono (testMap X g) hk
      dsimp only at H
      rw [onTest_ker, ← comap_comp, testMap_fst] at H
      rwa [onTest_ker]
    have H := congrArg (map · (onTest i T)) h
    rwa [map_comap_closed _ hl, map_comap_closed _ (by rwa [onTest_ker] : (onTest i T).ker ≤ I)] at H

/-- Transfer classification along a closed immersion. -/
def divisorParameterOfImmersion (i : Y ⟶ X) [IsClosedImmersion i.left] [IsFinite Y.hom]
    [LocallyOfFinitePresentation Y.hom] (D : Parameter Y) : DivisorParameter X i.left.ker where
  base := D.base
  separated := D.separated
  lfp := D.locallyOfFinitePresentation
  qc := parameter_quasiCompact D
  ideal := D.ideal.map (onTest i D.base)
  le := by
    rw [← onTest_ker]
    exact Scheme.Hom.le_ker_comp _ _
  flat := ((map_subschemeι_iff _ _ _).mpr (by rw [onTest_snd]; exact ⟨D.flat, D.finitelyPresented⟩)).1
  fp := ((map_subschemeι_iff _ _ _).mpr (by rw [onTest_snd]; exact ⟨D.flat, D.finitelyPresented⟩)).2
  classifies := by
    intro T I hI hfl hfp
    let L := I.comap (onTest i T)
    have he : L.map (onTest i T) = I := map_comap_closed _ (by rwa [onTest_ker])
    rw [← he] at hfl hfp
    have h := (map_subschemeι_iff _ _ _).mp ⟨hfl, hfp⟩
    rw [onTest_snd] at h
    obtain ⟨g, hg, huniq⟩ := D.classifies T L h.1 h.2
    exact ⟨g, (map_testMap i g D.ideal hI).mpr hg,
      fun u hu => huniq u ((map_testMap i u D.ideal hI).mp hu)⟩

/-- The parameter for closed subschemes inside a prescribed finite divisor
on a family over an affine base. -/
theorem exists_divisorParameter {R : CommRingCat.{u}} (X : Over (Spec R))
    (J : X.left.IdealSheafData) [IsFinite (J.subschemeι ≫ X.hom)] [Flat (J.subschemeι ≫ X.hom)]
    [LocallyOfFinitePresentation (J.subschemeι ≫ X.hom)] : Nonempty (DivisorParameter X J) := by
  let Y := Over.mk (J.subschemeι ≫ X.hom)
  let i : Y ⟶ X := Over.homMk J.subschemeι rfl
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion J.subschemeι)
  have : IsFinite Y.hom := inferInstanceAs (IsFinite (J.subschemeι ≫ X.hom))
  have : Flat Y.hom := inferInstanceAs (Flat (J.subschemeι ≫ X.hom))
  have : LocallyOfFinitePresentation Y.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (J.subschemeι ≫ X.hom))
  obtain ⟨D⟩ := finiteFlatSubschemeParameter R Y inferInstance inferInstance inferInstance
  rw [← show i.left.ker = J from J.ker_subschemeι]
  exact ⟨divisorParameterOfImmersion i D⟩

end Langlands.AlgebraicGeometry.NormalizationModuli
