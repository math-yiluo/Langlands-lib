import Langlands.AlgebraicGeometry.NormalizationModuli.NumeratorParameter
import Langlands.AlgebraicGeometry.NormalizationModuli.GlobalParameter
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

/-! # The open parameter for smooth bounded families -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Scheme.IdealSheafData FiniteFlatSubschemeParameter

section SmoothOpen

variable {Y S : Scheme.{u}} (p : Y ⟶ S) [IsProper p] [LocallyOfFinitePresentation p]

/-- The complement of the image of the nonsmooth locus. -/
def smoothBaseOpen : S.Opens :=
  ⟨(p '' (p.smoothLocus : Set Y)ᶜ)ᶜ, (p.isClosedMap _ p.smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩

/-- For a proper flat family locally of finite presentation this is the universal
open for smoothness, for arbitrary changes of base. -/
lemma smoothBaseOpen_iff [Flat p] {T Z : Scheme.{u}} {g : T ⟶ S} {a : Z ⟶ Y} {q : Z ⟶ T}
    (sq : IsPullback a q p g) : Set.range g ⊆ smoothBaseOpen p ↔ Smooth q := by
  have : LocallyOfFinitePresentation q := MorphismProperty.of_isPullback
    (P := @LocallyOfFinitePresentation) sq inferInstance
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,
    Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (.inl inferInstance)]
  constructor
  · intro h
    apply top_unique
    intro z _
    have hz : p (a z) ∈ Set.range g := ⟨q z, by rw [← Scheme.Hom.comp_apply,
      ← sq.w, Scheme.Hom.comp_apply]⟩
    change a z ∈ p.smoothLocus
    exact Classical.byContradiction fun hn => h hz ⟨a z, hn, rfl⟩
  · intro h s hs
    rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ : y ∈ Set.range (pullback.fst p g) := by rwa [Scheme.Pullback.range_fst]
    have hz : a (sq.isoPullback.inv z) ∈ p.smoothLocus :=
      h.ge (Set.mem_univ (sq.isoPullback.inv z))
    rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst] at hz
    exact hy hz

end SmoothOpen

lemma IsNumeratorIdeal.finite {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {J I : Y.IdealSheafData} (h : IsNumeratorIdeal J I) : IsFinite I.blowupMap := by
  apply h.finite_blowup
  intro U
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  exact Ideal.fg_of_isNoetherianRing _

variable {S : Scheme.{u}} {X T P : Over S} {J : X.left.IdealSheafData}

/-- The subfunctor of numerator ideals whose associated bounded family is smooth. -/
structure SmoothParameter (X : Over S) (J : X.left.IdealSheafData) where
  base : Over S
  separated : IsSeparated base.hom
  lfp : LocallyOfFinitePresentation base.hom
  qc : QuasiCompact base.hom
  ideal : (pullback X.hom base.hom).IdealSheafData
  numerator : IsFlatNumeratorIdeal (pullback.snd X.hom base.hom)
    (J.comap (pullback.fst X.hom base.hom)) ideal
  fp : LocallyOfFinitePresentation (ideal.subschemeι ≫ pullback.snd X.hom base.hom)
  smooth : Smooth (ideal.blowupMap ≫ pullback.snd X.hom base.hom)
  classifies : ∀ (T : Over S) (I : (pullback X.hom T.hom).IdealSheafData),
    IsFlatNumeratorIdeal (pullback.snd X.hom T.hom) (J.comap (pullback.fst X.hom T.hom)) I →
    LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd X.hom T.hom) →
    Smooth (I.blowupMap ≫ pullback.snd X.hom T.hom) →
    ∃! g : T ⟶ base, ideal.comap (testMap X g) = I

lemma IsBoundedMap.smooth_blowup {Y Z : Scheme.{u}} {I K : Y.IdealSheafData}
    {ξ : Z ⟶ Y} (h : IsBoundedMap ξ K I) (p : Y ⟶ S) [Smooth (ξ ≫ p)] :
    Smooth (I.blowupMap ≫ p) := by
  obtain ⟨e, he, -⟩ := h.isNumeratorIdeal.blowup.existsUnique_iso h
  rw [← he, Category.assoc]
  infer_instance

namespace NumeratorParameter

variable (D : NumeratorParameter X J)

lemma onTest (g : T ⟶ D.base) : IsFlatNumeratorIdeal (pullback.snd X.hom T.hom)
    (J.comap (pullback.fst X.hom T.hom)) (D.ideal.comap (testMap X g)) := by
  have h := D.numerator.baseChange (testMap_isPullback X g)
  rwa [← comap_comp, testMap_fst] at h

lemma blowup_pullback (g : T ⟶ D.base) :
    ∃! v, IsPullback v (D.ideal.comap (testMap X g)).blowupMap D.ideal.blowupMap (testMap X g) := by
  have := D.numerator.2.1
  have := D.numerator.2.2
  exact (D.numerator.1.blowup.existsUnique_pullback_iff (testMap_isPullback X g)
    (D.numerator.baseChange (testMap_isPullback X g)).1.blowup).mpr rfl

/-- Restrict to the open where the bounded family is smooth over its base. -/
theorem smoothParameter [IsLocallyNoetherian S] [IsProper X.hom] [Flat X.hom]
    (D : NumeratorParameter X J) : Nonempty (SmoothParameter X J) := by
  have := D.lfp
  have := D.separated
  have := D.qc
  have := LocallyOfFiniteType.isLocallyNoetherian D.base.hom
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd X.hom D.base.hom)
  have := D.numerator.2.2
  have := D.numerator.1.finite
  let p := D.ideal.blowupMap ≫ pullback.snd X.hom D.base.hom
  have : Flat p := D.numerator.1.blowup.flat (f := pullback.snd X.hom D.base.hom)
  have : IsProper p := by unfold p; infer_instance
  have : LocallyOfFinitePresentation p := by unfold p; infer_instance
  let U := smoothBaseOpen p
  have criterion (T : Over S) (g : T ⟶ D.base) :
      Set.range g.left ⊆ Set.range U.ι ↔
      Smooth ((D.ideal.comap (testMap X g)).blowupMap ≫ pullback.snd X.hom T.hom) := by
    obtain ⟨v, hv, -⟩ := D.blowup_pullback g
    rw [Scheme.Opens.range_ι]
    exact smoothBaseOpen_iff p (hv.paste_vert (testMap_isPullback X g))
  let P := Over.mk (U.ι ≫ D.base.hom)
  let j : P ⟶ D.base := Over.homMk U.ι rfl
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have := Over.mono_of_mono_left j
  refine ⟨⟨P, ?_, ?_, ?_, D.ideal.comap (testMap X j), D.onTest j, fp_testMap j _ D.fp,
    (criterion P j).mp (Set.Subset.refl _), ?_⟩⟩
  · rw [← Over.w j]; infer_instance
  · rw [← Over.w j]; infer_instance
  · rw [← Over.w j]; infer_instance
  · intro T I hi hp hs
    obtain ⟨g, hg, hu⟩ := D.classifies T I hi hp
    have hr := (criterion T g).mpr (by rw [hg]; exact hs)
    let k : T ⟶ P := Over.homMk (IsOpenImmersion.lift U.ι g.left hr) (by
      change _ ≫ U.ι ≫ D.base.hom = T.hom
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w])
    have hk : k ≫ j = g := Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι g.left hr)
    rw [← hk, testMap_comp, comap_comp] at hg
    refine ⟨k, hg, fun l hl => (cancel_mono j).mp ((hu (l ≫ j) ?_).trans hk.symm)⟩
    simpa only [testMap_comp, comap_comp] using hl

end NumeratorParameter

/-- Existence of the smooth parameter for a finite relative divisor and its double. -/
theorem exists_smoothParameter [IsLocallyNoetherian S] (X : Over S) [IsProper X.hom]
    [Flat X.hom] (J : X.left.IdealSheafData) (hJ : IsFiniteRelativeDivisor X.hom J)
    (hJ₂ : IsFiniteRelativeDivisor X.hom (J ^ 2)) : Nonempty (SmoothParameter X J) := by
  let Y := Over.mk (J.subschemeι ≫ X.hom)
  let i : Y ⟶ X := Over.homMk J.subschemeι rfl
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion J.subschemeι)
  have : IsFinite Y.hom := hJ.2.1
  have : Flat Y.hom := hJ.1.2
  have : LocallyOfFinitePresentation Y.hom := hJ.2.2
  obtain ⟨D⟩ := exists_parameter Y
  have hd : Nonempty (DivisorParameter X J) := by
    rw [← show i.left.ker = J from J.ker_subschemeι]
    exact ⟨divisorParameterOfImmersion i D⟩
  obtain ⟨E⟩ := hd
  obtain ⟨F⟩ := E.numeratorParameter hJ hJ₂
  exact F.smoothParameter


end Langlands.AlgebraicGeometry.NormalizationModuli
