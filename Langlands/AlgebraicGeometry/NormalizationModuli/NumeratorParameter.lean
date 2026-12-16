import Langlands.AlgebraicGeometry.NormalizationModuli.FlatFamily
import Langlands.AlgebraicGeometry.NormalizationModuli.ClosedInclusion
import Langlands.AlgebraicGeometry.NormalizationModuli.DivisorParameter

/-! # The closed locus of numerator ideals -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Scheme.IdealSheafData FiniteFlatSubschemeParameter

variable {S : Scheme.{u}} {X T P : Over S} {J : X.left.IdealSheafData}

/-- A parameter for numerator ideals with flat locally finitely presented quotient. -/
structure NumeratorParameter (X : Over S) (J : X.left.IdealSheafData) where
  base : Over S
  separated : IsSeparated base.hom
  lfp : LocallyOfFinitePresentation base.hom
  qc : QuasiCompact base.hom
  ideal : (pullback X.hom base.hom).IdealSheafData
  numerator : IsFlatNumeratorIdeal (pullback.snd X.hom base.hom)
    (J.comap (pullback.fst X.hom base.hom)) ideal
  fp : LocallyOfFinitePresentation (ideal.subschemeι ≫ pullback.snd X.hom base.hom)
  classifies : ∀ (T : Over S) (I : (pullback X.hom T.hom).IdealSheafData),
    IsFlatNumeratorIdeal (pullback.snd X.hom T.hom) (J.comap (pullback.fst X.hom T.hom)) I →
    LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd X.hom T.hom) →
    ∃! g : T ⟶ base, ideal.comap (testMap X g) = I

theorem IsFiniteRelativeDivisor.finite_of_le {Z : Scheme.{u}} {f : Z ⟶ S}
    {K L : Z.IdealSheafData} (h : IsFiniteRelativeDivisor f K) (e : K ≤ L) :
    IsFinite (L.subschemeι ≫ f) := by
  have := h.2.1
  rw [← inclusion_subschemeι_assoc e]
  infer_instance

theorem fp_testMap (g : T ⟶ P) (I : (pullback X.hom P.hom).IdealSheafData)
    (h : LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd X.hom P.hom)) :
    LocallyOfFinitePresentation ((I.comap (testMap X g)).subschemeι ≫ pullback.snd X.hom T.hom) :=
  MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    ((HilbertSchemeUniversalFamily.isPullback_comap (testMap X g) I).flip.paste_vert (testMap_isPullback X g)) h

/-- Impose the multiplication law on the universal ideal by closed immersion. -/
theorem DivisorParameter.closed_numerator [IsLocallyNoetherian S] (D : DivisorParameter X J)
    (hJ : IsFiniteRelativeDivisor X.hom J) (hJ₂ : IsFiniteRelativeDivisor X.hom (J ^ 2)) :
    ∃ (P : Over S) (j : P ⟶ D.base), IsClosedImmersion j.left ∧
      ∀ (T : Over S) (g : T ⟶ D.base), (∃ k : T ⟶ P, k ≫ j = g) ↔
        IsFlatNumeratorIdeal (pullback.snd X.hom T.hom) (J.comap (pullback.fst X.hom T.hom))
          (D.ideal.comap (testMap X g)) := by
  have := D.lfp
  have := LocallyOfFiniteType.isLocallyNoetherian D.base.hom
  let f := pullback.snd X.hom D.base.hom
  let K := J.comap (pullback.fst X.hom D.base.hom)
  have hK : IsFiniteRelativeDivisor f K := hJ.baseChange (IsPullback.of_hasPullback _ _)
  have hK₂ : IsFiniteRelativeDivisor f (K ^ 2) := by
    unfold K
    rw [← comap_pow]
    exact hJ₂.baseChange (IsPullback.of_hasPullback _ _)
  have hf : Flat (D.ideal.subschemeι ≫ f) := D.flat
  have : Flat ((K * D.ideal).subschemeι ≫ f) := flat_product hK.1
  have : IsFinite ((K * D.ideal).subschemeι ≫ f) := hK₂.finite_of_le (by
    rw [pow_two]
    exact fun U => Ideal.mul_mono le_rfl (D.le U))
  obtain ⟨Z, z, hz, he⟩ := closed_inclusion_locus f (D.ideal ^ 2) (K * D.ideal)
  let P := Over.mk (z ≫ D.base.hom)
  let j : P ⟶ D.base := Over.homMk z rfl
  refine ⟨P, j, hz, fun T g => ?_⟩
  have eq : (∃ k : T ⟶ P, k ≫ j = g) ↔ ∃ k : T.left ⟶ Z, k ≫ z = g.left := by
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.left, rfl⟩
    · rintro ⟨k, hk⟩
      exact ⟨Over.homMk k (by change k ≫ z ≫ D.base.hom = T.hom; rw [← Category.assoc, hk, Over.w]),
        Over.OverMorphism.ext hk⟩
  have ht := hJ.baseChange (IsPullback.of_hasPullback X.hom T.hom)
  have hi := comap_mono (testMap X g) D.le
  dsimp only at hi
  rw [← comap_comp, testMap_fst] at hi
  rw [eq, he (testMap_isPullback X g), comap_pow, comap_mul]
  dsimp only [K]
  rw [← comap_comp, testMap_fst]
  exact ⟨fun h => ⟨⟨ht.1.1, hi, h⟩, ht.1.2, MorphismProperty.of_isPullback (P := @Flat)
    ((HilbertSchemeUniversalFamily.isPullback_comap (testMap X g) D.ideal).flip.paste_vert (testMap_isPullback X g))
      D.flat⟩, fun h => h.1.2.2⟩

/-- Restrict a divisor parameter to the closed locus of numerator ideals. -/
theorem DivisorParameter.numeratorParameter [IsLocallyNoetherian S] (D : DivisorParameter X J)
    (hJ : IsFiniteRelativeDivisor X.hom J) (hJ₂ : IsFiniteRelativeDivisor X.hom (J ^ 2)) :
    Nonempty (NumeratorParameter X J) := by
  obtain ⟨P, j, hj, hj'⟩ := D.closed_numerator hJ hJ₂
  have := D.lfp
  have := D.separated
  have := D.qc
  have := LocallyOfFiniteType.isLocallyNoetherian D.base.hom
  have := Over.mono_of_mono_left j
  refine ⟨⟨P, ?_, ?_, ?_, D.ideal.comap (testMap X j), (hj' P j).mp ⟨𝟙 P, Category.id_comp j⟩,
    fp_testMap j _ D.fp, ?_⟩⟩
  · rw [← Over.w j]; infer_instance
  · rw [← Over.w j]; infer_instance
  · rw [← Over.w j]; infer_instance
  · intro T I hi hp
    obtain ⟨g, hg, hu⟩ := D.classifies T I hi.1.2.1 hi.2.2 hp
    obtain ⟨k, rfl⟩ := (hj' T g).mpr (by rw [hg]; exact hi)
    rw [testMap_comp, comap_comp] at hg
    refine ⟨k, hg, fun l hl => (cancel_mono j).mp (hu (l ≫ j) ?_)⟩
    simpa only [testMap_comp, comap_comp] using hl

/-- Existence over an affine locally Noetherian base. -/
theorem exists_numeratorParameter {R : CommRingCat.{u}} [IsLocallyNoetherian (Spec R)]
    (X : Over (Spec R)) (J : X.left.IdealSheafData) (hJ : IsFiniteRelativeDivisor X.hom J)
    (hJ₂ : IsFiniteRelativeDivisor X.hom (J ^ 2)) : Nonempty (NumeratorParameter X J) := by
  have := hJ.1.2
  have := hJ.2.1
  have := hJ.2.2
  obtain ⟨D⟩ := exists_divisorParameter X J
  exact D.numeratorParameter hJ hJ₂

end Langlands.AlgebraicGeometry.NormalizationModuli
