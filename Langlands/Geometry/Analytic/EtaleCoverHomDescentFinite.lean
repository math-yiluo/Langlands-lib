import Langlands.Geometry.Analytic.FiniteEtalePieceCharts
import Langlands.Geometry.Analytic.FiniteEtaleAffinoidHomDescentStatement
import Langlands.Geometry.Analytic.EtaleCoverHomDescentReduction
import Langlands.Geometry.Analytic.SmallAffinoidEtaleRealization
import Langlands.Geometry.Analytic.GeneralizedAffinoid.FiniteBanachPushout.Proof
import Langlands.Geometry.Analytic.GeneralizedAffinoid.FiniteTensorComparison.Proof

/-! # Descent along jointly surjective étale families from finite étale affinoid descent -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits Set

namespace Langlands.Analytic.SaturatedAtlasPresentation

open PresentedAffinoidAlgebra IndexedAffinoidAtlas AffinoidAtlasPresentation
open scoped Topology

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- A bounded map surjective on Banach spectra induces a surjective map of the points of
the localized small spectra. -/
theorem surjective_localizedSpaceFunctor_map_smallMap {R S : PresentedAffinoidAlgebra K}
    [Small.{v} (BanachSpectrum R)] [Small.{v} (BanachSpectrum S)] (f : BoundedAlgHom K R S)
    (hf : Function.Surjective (BanachSpectrum.comap f.toBoundedRingHom)) :
    Function.Surjective
      (localizedSpaceFunctor.map (localizationFunctor.map (SmallAffinoidSpectrum.map.{u, v} f))) := by
  intro x
  rw [localizedSpaceFunctor_map]
  obtain ⟨z, rfl⟩ := (SmallAffinoidSpectrum.spectrumHomeomorph.{u, v} R).surjective x
  obtain ⟨y, hy⟩ := hf z
  refine ⟨SmallAffinoidSpectrum.spectrumHomeomorph.{u, v} S y, ?_⟩
  exact (SmallAffinoidSpectrum.map_spectrumHomeomorph.{u, v} f y).trans
    (congrArg (SmallAffinoidSpectrum.spectrumHomeomorph.{u, v} R) hy)

section Pieces

variable {ι : Type w} {B : AffinoidAtlasPresentation.{u, v, v} K}
  {A : ι → AffinoidAtlasPresentation.{u, v, v} K}
  (E : ∀ j, StrongHom (A j).saturatedPresentation B.saturatedPresentation)

/-- A finite étale piece of the `j`-th member of a family of strong maps: a recognized
source chart, a recognized target chart containing its image, and a bounded pullback
that is finite Banach, algebraically finite étale and surjective on spectra. -/
structure FiniteEtalePieceAt (j : ι) where
  /-- The recognized source chart. -/
  source : (A j).atlas.saturatedAtlas.RecognizedSubset
  /-- The recognized target chart. -/
  target : B.atlas.saturatedAtlas.RecognizedSubset
  admissible : (E j).baseMap '' range source.chart ⊆ range target.chart
  isFiniteBanach : ((E j).fullRecognitionPairs.pullback source target admissible).IsFiniteBanach
  finiteEtale :
    ((E j).fullRecognitionPairs.pullback source target admissible).AlgebraicallyFiniteEtale
  surjective : Function.Surjective (BanachSpectrum.comap
    ((E j).fullRecognitionPairs.pullback source target admissible).toBoundedRingHom)

variable {E}

namespace FiniteEtalePieceAt

variable {j : ι} (τ : FiniteEtalePieceAt E j)

/-- The bounded pullback of the piece. -/
abbrev map := (E j).fullRecognitionPairs.pullback τ.source τ.target τ.admissible

instance smallSource :
    Small.{v} (BanachSpectrum ((A j).fullRecognitionPresentation.atlas.algebra τ.source)) :=
  small_of_injective ((A j).fullRecognitionPresentation.atlas.isEmbedding_chart τ.source).injective

instance smallTarget :
    Small.{v} (BanachSpectrum (B.fullRecognitionPresentation.atlas.algebra τ.target)) :=
  small_of_injective (B.fullRecognitionPresentation.atlas.isEmbedding_chart τ.target).injective

instance smallSource' :
    Small.{v} (BanachSpectrum ((ofFullRecognition (A j)).presentation.atlas.algebra τ.source)) :=
  τ.smallSource

instance smallTarget' :
    Small.{v} (BanachSpectrum ((ofFullRecognition B).presentation.atlas.algebra τ.target)) :=
  τ.smallTarget

/-- The localized spectrum map of the piece. -/
abbrev spectrumMap :
    localizationFunctor.obj ((ofFullRecognition (A j)).smallChartSpectrum τ.source) ⟶
      localizationFunctor.obj ((ofFullRecognition B).smallChartSpectrum τ.target) :=
  localizationFunctor.map (SmallAffinoidSpectrum.map.{u, v} τ.map)

/-- The localized inclusion of the source chart. -/
abbrev sourceIncl :
    localizationFunctor.obj ((ofFullRecognition (A j)).smallChartSpectrum τ.source) ⟶
      localizationFunctor.obj (ofFullRecognition (A j)) :=
  localizationFunctor.map ((ofFullRecognition (A j)).smallChartSpectrumInclusion τ.source)

/-- The localized inclusion of the target chart. -/
abbrev targetIncl :
    localizationFunctor.obj ((ofFullRecognition B).smallChartSpectrum τ.target) ⟶
      localizationFunctor.obj (ofFullRecognition B) :=
  localizationFunctor.map ((ofFullRecognition B).smallChartSpectrumInclusion τ.target)

theorem sourceIncl_comp :
    τ.sourceIncl ≫ (E j).fullRecognitionLocalizedHom = τ.spectrumMap ≫ τ.targetIncl :=
  smallChartSpectrumInclusion_comp_fullRecognition (E j) τ.source τ.target τ.admissible

theorem etale_spectrumMap : etale τ.spectrumMap :=
  SmallAffinoidSpectrum.map_etale_of_finite_pointwiseEtale τ.map
    AffinoidPushout.finiteBanachPushout AffinoidPushout.finiteTensorComparison
    τ.isFiniteBanach (fun s => τ.finiteEtale.isEtaleAtPoint s)

theorem surjective_spectrumMap :
    Function.Surjective (localizedSpaceFunctor.map τ.spectrumMap) :=
  surjective_localizedSpaceFunctor_map_smallMap τ.map τ.surjective

end FiniteEtalePieceAt

end Pieces

section Core

theorem locallyRefines_univ_of_isQuasinet {X : Type*} [TopologicalSpace X] {τ : Set (Set X)}
    (h : AtlasTopology.IsQuasinet τ) : AtlasTopology.LocallyRefines τ {univ} := by
  intro U hU x _
  rw [mem_singleton_iff] at hU
  subst hU
  obtain ⟨σ, hσ, hστ, hx, hn⟩ := h x
  exact ⟨σ, hσ, hστ, fun V hV => ⟨subset_univ _, hx V hV⟩, by rwa [nhdsWithin_univ]⟩

variable {ι : Type w} {B : AffinoidAtlasPresentation.{u, v, v} K}
  {A : ι → AffinoidAtlasPresentation.{u, v, v} K}
  {E : ∀ j, StrongHom (A j).saturatedPresentation B.saturatedPresentation}

/-- The target charts of the finite étale pieces of a jointly surjective family of strong
étale maps form a quasinet. -/
theorem locallyRefines_finiteEtalePieceTargets (hE : ∀ j, (E j).IsEtaleAllPieces)
    (hcov : ∀ y : B.space, ∃ j z, (E j).baseMap z = y) :
    AtlasTopology.LocallyRefines (X := B.space)
      (range (fun τ : Σ j, FiniteEtalePieceAt E j => range τ.2.target.chart)) {univ} := by
  let a := B.atlas.saturatedAtlas
  refine AtlasTopology.LocallyRefines.trans
    (locallyRefines_univ_of_isQuasinet a.isNet_chartFamily.1) ?_
  rintro U ⟨c, rfl⟩ s ⟨x, rfl⟩
  obtain ⟨j, z, hz⟩ := hcov (a.chart c x)
  obtain ⟨k, P, h, -, -, hWc, hWn, hfin, het, hsurj⟩ :=
    (hE j).exists_surjective_finiteEtalePair z c x hz.symm Filter.univ_mem
  let W := a.originalRecognitionIndex k
  have hx : x ∈ a.chart c ⁻¹' W.locus := mem_of_mem_nhds hWn
  refine ⟨{range W.chart}, finite_singleton _,
    singleton_subset_iff.mpr ⟨⟨j, ⟨P, W, h, hfin, het, hsurj⟩⟩, rfl⟩, ?_, ?_⟩
  · intro V hV
    rw [mem_singleton_iff] at hV
    subst hV
    rw [W.range_chart]
    exact ⟨hWc, hx⟩
  · show ⋃₀ {range W.chart} ∈ 𝓝[range (a.chart c)] (a.chart c x)
    rw [sUnion_singleton, W.range_chart, ← (a.isEmbedding_chart c).map_nhds_eq]
    exact hWn

/-- The source charts of the finite étale pieces of one strong étale map form a quasinet
of its source. -/
theorem locallyRefines_finiteEtalePieceSources (hE : ∀ j, (E j).IsEtaleAllPieces) (j : ι) :
    AtlasTopology.LocallyRefines (X := (A j).space)
      (range (fun τ : FiniteEtalePieceAt E j => range τ.source.chart)) {univ} := by
  let a := B.atlas.saturatedAtlas
  let g : (A j).space → B.space := (E j).baseMap
  have hg : Continuous g := (E j).baseMap.continuous
  refine AtlasTopology.LocallyRefines.trans
    (υ := range (fun c => g ⁻¹' range (a.chart c))) ?_ ?_
  · intro U hU y _
    rw [mem_singleton_iff] at hU
    subst hU
    obtain ⟨σ, hσ, hστ, hx, hn⟩ := a.isNet_chartFamily.1 (g y)
    refine ⟨(fun V => g ⁻¹' V) '' σ, hσ.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨V, hV, rfl⟩
      obtain ⟨c, rfl⟩ := hστ hV
      exact ⟨c, rfl⟩
    · rintro _ ⟨V, hV, rfl⟩
      exact ⟨subset_univ _, hx V hV⟩
    · rw [nhdsWithin_univ, sUnion_image]
      have he : (⋃ V ∈ σ, g ⁻¹' V) = g ⁻¹' ⋃₀ σ := by
        rw [sUnion_eq_biUnion, preimage_iUnion₂]
      rw [he]
      exact hg.continuousAt.preimage_mem_nhds hn
  · rintro U ⟨c, rfl⟩ y ⟨x, hx⟩
    obtain ⟨k, P, h, V, hV, hyV, hP, hWc, hWn, hfin, het, hsurj⟩ :=
      (hE j).exists_surjective_finiteEtalePair_open y c x hx
    let W := a.originalRecognitionIndex k
    have hP' : P.locus = V ∩ g ⁻¹' W.locus := hP
    have hxW : g y ∈ W.locus := by
      have hx' : x ∈ a.chart c ⁻¹' W.locus := mem_of_mem_nhds hWn
      rw [← hx]
      exact hx'
    refine ⟨{range P.chart}, finite_singleton _,
      singleton_subset_iff.mpr ⟨⟨P, W, h, hfin, het, hsurj⟩, rfl⟩, ?_, ?_⟩
    · intro V' hV'
      rw [mem_singleton_iff] at hV'
      subst hV'
      rw [P.range_chart, hP']
      exact ⟨fun t ht => hWc ht.2, hyV, hxW⟩
    · show ⋃₀ {range P.chart} ∈ 𝓝[g ⁻¹' range (a.chart c)] y
      rw [sUnion_singleton, P.range_chart, hP']
      have hW : W.locus ∈ 𝓝[range (a.chart c)] (g y) := by
        rw [← hx, ← (a.isEmbedding_chart c).map_nhds_eq]
        exact hWn
      have h1 : g ⁻¹' W.locus ∈ 𝓝[g ⁻¹' range (a.chart c)] y :=
        hg.continuousWithinAt.preimage_mem_nhdsWithin'' hW rfl
      exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV)) h1

/-- Descent of morphisms along a jointly surjective family of strong étale maps, viewed on
full recognitions, from descent along finite étale affinoid covers. -/
theorem exists_hom_of_strongEtale_family (hF : FiniteEtaleAffinoidHomDescentStatement.{u, v})
    (hE : ∀ j, (E j).IsEtaleAllPieces) (hcov : ∀ y : B.space, ∃ j z, (E j).baseMap z = y)
    {T : LocalizedCategory.{u, v, v} (K := K)}
    (m : ∀ j, localizationFunctor.obj (ofFullRecognition (A j)) ⟶ T)
    (hm : ∀ (Z : LocalizedCategory.{u, v, v} (K := K)) (j k : ι)
      (a : Z ⟶ localizationFunctor.obj (ofFullRecognition (A j)))
      (b : Z ⟶ localizationFunctor.obj (ofFullRecognition (A k))),
      a ≫ (E j).fullRecognitionLocalizedHom = b ≫ (E k).fullRecognitionLocalizedHom →
        a ≫ m j = b ≫ m k) :
    ∃ l : localizationFunctor.obj (ofFullRecognition B) ⟶ T,
      ∀ j, (E j).fullRecognitionLocalizedHom ≫ l = m j := by
  classical
  have hloc (τ : Σ j, FiniteEtalePieceAt E j) :
      ∃ h : localizationFunctor.obj ((ofFullRecognition B).smallChartSpectrum τ.2.target) ⟶ T,
        τ.2.spectrumMap ≫ h = τ.2.sourceIncl ≫ m τ.1 := by
    obtain ⟨j, τ⟩ := τ
    have hc : ∀ (Z : LocalizedCategory.{u, v, v} (K := K))
        (a b : Z ⟶ localizationFunctor.obj ((ofFullRecognition (A j)).smallChartSpectrum τ.source)),
        a ≫ τ.spectrumMap = b ≫ τ.spectrumMap →
          a ≫ (τ.sourceIncl ≫ m j) = b ≫ (τ.sourceIncl ≫ m j) := by
      intro Z a b hab
      have h1 : (a ≫ τ.sourceIncl) ≫ (E j).fullRecognitionLocalizedHom =
          (b ≫ τ.sourceIncl) ≫ (E j).fullRecognitionLocalizedHom :=
        calc (a ≫ τ.sourceIncl) ≫ (E j).fullRecognitionLocalizedHom
            = a ≫ (τ.sourceIncl ≫ (E j).fullRecognitionLocalizedHom) := Category.assoc _ _ _
          _ = a ≫ (τ.spectrumMap ≫ τ.targetIncl) := congrArg (a ≫ ·) τ.sourceIncl_comp
          _ = (a ≫ τ.spectrumMap) ≫ τ.targetIncl := (Category.assoc _ _ _).symm
          _ = (b ≫ τ.spectrumMap) ≫ τ.targetIncl := congrArg (· ≫ τ.targetIncl) hab
          _ = b ≫ (τ.spectrumMap ≫ τ.targetIncl) := Category.assoc _ _ _
          _ = b ≫ (τ.sourceIncl ≫ (E j).fullRecognitionLocalizedHom) :=
              congrArg (b ≫ ·) τ.sourceIncl_comp.symm
          _ = (b ≫ τ.sourceIncl) ≫ (E j).fullRecognitionLocalizedHom := (Category.assoc _ _ _).symm
      exact (Category.assoc _ _ _).symm.trans ((hm Z j j _ _ h1).trans (Category.assoc _ _ _))
    exact hF K _ _ τ.map τ.isFiniteBanach τ.finiteEtale τ.surjective T _ hc
  choose l hl using hloc
  have hcompat (τ τ' : Σ j, FiniteEtalePieceAt E j) (Z : LocalizedCategory.{u, v, v} (K := K))
      (a : Z ⟶ localizationFunctor.obj ((ofFullRecognition B).smallChartSpectrum τ.2.target))
      (b : Z ⟶ localizationFunctor.obj ((ofFullRecognition B).smallChartSpectrum τ'.2.target))
      (hab : a ≫ τ.2.targetIncl = b ≫ τ'.2.targetIncl) : a ≫ l τ = b ≫ l τ' := by
    obtain ⟨Z₁, p₁, c₁, hpb₁, hc₁⟩ :=
      localizedEtalePullbackBaseChange (K := K) τ.2.spectrumMap a τ.2.etale_spectrumMap
    obtain ⟨Z₂, p₂, c₂, hpb₂, hc₂⟩ :=
      localizedEtalePullbackBaseChange (K := K) τ'.2.spectrumMap (c₁ ≫ b)
        τ'.2.etale_spectrumMap
    apply etaleCoverHomExt (ι := PUnit.{1}) (fun _ => c₂ ≫ c₁) (fun _ => etale_comp hc₂ hc₁)
    · intro z
      obtain ⟨w₁, hw₁⟩ := τ.2.surjective_spectrumMap (localizedSpaceFunctor.map a z)
      obtain ⟨z₁, -, hz₁⟩ :=
        exists_point_of_isPullback_of_etale hpb₁ τ.2.etale_spectrumMap w₁ z hw₁
      obtain ⟨w₂, hw₂⟩ :=
        τ'.2.surjective_spectrumMap (localizedSpaceFunctor.map (c₁ ≫ b) z₁)
      obtain ⟨z₂, -, hz₂⟩ :=
        exists_point_of_isPullback_of_etale hpb₂ τ'.2.etale_spectrumMap w₂ z₁ hw₂
      refine ⟨PUnit.unit, z₂, ?_⟩
      rw [Functor.map_comp, TopCat.comp_app, hz₂, hz₁]
    · intro _
      have e₁ : (c₂ ≫ c₁) ≫ a ≫ l τ = (c₂ ≫ p₁ ≫ τ.2.sourceIncl) ≫ m τ.1 := by
        calc (c₂ ≫ c₁) ≫ a ≫ l τ = c₂ ≫ (c₁ ≫ a) ≫ l τ := by simp only [Category.assoc]
          _ = c₂ ≫ (p₁ ≫ τ.2.spectrumMap) ≫ l τ := by rw [hpb₁.w]
          _ = c₂ ≫ p₁ ≫ (τ.2.spectrumMap ≫ l τ) := by simp only [Category.assoc]
          _ = (c₂ ≫ p₁ ≫ τ.2.sourceIncl) ≫ m τ.1 := by rw [hl]; simp only [Category.assoc]
      have e₂ : (c₂ ≫ c₁) ≫ b ≫ l τ' = (p₂ ≫ τ'.2.sourceIncl) ≫ m τ'.1 := by
        calc (c₂ ≫ c₁) ≫ b ≫ l τ' = (c₂ ≫ c₁ ≫ b) ≫ l τ' := by simp only [Category.assoc]
          _ = (p₂ ≫ τ'.2.spectrumMap) ≫ l τ' := by rw [hpb₂.w]
          _ = p₂ ≫ (τ'.2.spectrumMap ≫ l τ') := by simp only [Category.assoc]
          _ = (p₂ ≫ τ'.2.sourceIncl) ≫ m τ'.1 := by rw [hl]; simp only [Category.assoc]
      rw [e₁, e₂]
      apply hm
      calc (c₂ ≫ p₁ ≫ τ.2.sourceIncl) ≫ (E τ.1).fullRecognitionLocalizedHom
          = c₂ ≫ p₁ ≫ (τ.2.sourceIncl ≫ (E τ.1).fullRecognitionLocalizedHom) := by
            simp only [Category.assoc]
        _ = c₂ ≫ (p₁ ≫ τ.2.spectrumMap) ≫ τ.2.targetIncl := by
            rw [τ.2.sourceIncl_comp]; simp only [Category.assoc]
        _ = c₂ ≫ c₁ ≫ a ≫ τ.2.targetIncl := by rw [hpb₁.w]; simp only [Category.assoc]
        _ = (c₂ ≫ c₁ ≫ b) ≫ τ'.2.targetIncl := by rw [hab]; simp only [Category.assoc]
        _ = (p₂ ≫ τ'.2.spectrumMap) ≫ τ'.2.targetIncl := by rw [hpb₂.w]
        _ = (p₂ ≫ τ'.2.sourceIncl) ≫ (E τ'.1).fullRecognitionLocalizedHom := by
            rw [Category.assoc, Category.assoc, τ'.2.sourceIncl_comp]
  obtain ⟨L, hL⟩ := exists_hom_of_chartCover (A := ofFullRecognition B)
    (fun τ : Σ j, FiniteEtalePieceAt E j => τ.2.target)
    (locallyRefines_finiteEtalePieceTargets hE hcov) l
    (fun τ τ' Z a b hab => hcompat τ τ' Z a b hab)
  refine ⟨L, fun j => ?_⟩
  apply localizedHom_ext_of_chartCover (A := ofFullRecognition (A j))
    (fun τ : FiniteEtalePieceAt E j => τ.source) (locallyRefines_finiteEtalePieceSources hE j)
  intro τ
  change τ.sourceIncl ≫ (E j).fullRecognitionLocalizedHom ≫ L = τ.sourceIncl ≫ m j
  rw [← Category.assoc, τ.sourceIncl_comp, Category.assoc]
  have h1 := hL ⟨j, τ⟩
  have h2 := hl ⟨j, τ⟩
  change τ.targetIncl ≫ L = l ⟨j, τ⟩ at h1
  rw [h1, h2]

end Core

section Transport

/-- Descent of morphisms along jointly surjective étale families follows from descent along
finite étale spectrum-surjective maps of affinoid spaces. -/
theorem etaleCoverHomDescent_of_finiteEtaleAffinoidHomDescent
    (hF : FiniteEtaleAffinoidHomDescentStatement.{u, v}) :
    EtaleCoverHomDescentStatement.{u, v, w} := by
  intro K _ _ _ S T ι U q m hq hcov hm
  obtain ⟨B, ⟨eS⟩⟩ := exists_iso_localizationFunctor_obj_ofSaturation S
  choose A E r hE hr using fun j => exists_strongEtale_representative (q j ≫ eS.inv)
    (etale_comp (hq j) (etale_of_isIso eS.inv))
  let φB := localizedQuasiIso (StrongHom.localDomainToFullRecognitionHom B)
    B.localDomainToFullRecognition_isQuasiIso
  let φA := fun j => localizedQuasiIso (StrongHom.localDomainToFullRecognitionHom (A j))
    (A j).localDomainToFullRecognition_isQuasiIso
  have hnat (j : ι) : (φA j).hom ≫ (E j).fullRecognitionLocalizedHom =
      localizationFunctor.map (E j) ≫ φB.hom :=
    (E j).localizationFunctor_map_comp_fullRecognitionLocalizedHom.trans
      (localizationFunctor.map_comp (E j) (StrongHom.localDomainToFullRecognitionHom B))
  let ψ : localizationFunctor.obj (ofFullRecognition B) ≅ S := φB.symm ≪≫ eS
  have h1 (j : ι) : (r j).hom ≫ q j = localizationFunctor.map (E j) ≫ eS.hom := by
    rw [← hr j]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hq' (j : ι) : (φA j).inv ≫ (r j).hom ≫ q j = (E j).fullRecognitionLocalizedHom ≫ ψ.hom := by
    calc (φA j).inv ≫ (r j).hom ≫ q j
        = (φA j).inv ≫ (localizationFunctor.map (E j) ≫ φB.hom) ≫ φB.inv ≫ eS.hom := by
          rw [h1 j]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (φA j).inv ≫ ((φA j).hom ≫ (E j).fullRecognitionLocalizedHom) ≫ φB.inv ≫ eS.hom := by
          rw [hnat j]
      _ = (E j).fullRecognitionLocalizedHom ≫ ψ.hom := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, ψ, Iso.trans_hom, Iso.symm_hom]
  have hcov' (y : B.space) : ∃ j z, (E j).baseMap z = y := by
    obtain ⟨j, w, hw⟩ := hcov (localizedSpaceFunctor.map eS.hom y)
    let z := localizedSpaceFunctor.map (r j).inv w
    refine ⟨j, z, (TopCat.homeoOfIso (localizedSpaceFunctor.mapIso eS)).injective ?_⟩
    have hz : localizedSpaceFunctor.map (r j).hom z = w :=
      congrArg (fun p : localizedSpaceFunctor.obj (U j) ⟶ _ => p w)
        (localizedSpaceFunctor.mapIso (r j)).inv_hom_id
    change localizedSpaceFunctor.map eS.hom ((E j).baseMap z) = localizedSpaceFunctor.map eS.hom y
    calc _ = localizedSpaceFunctor.map (localizationFunctor.map (E j) ≫ eS.hom) z := by
          rw [Functor.map_comp, TopCat.comp_app, localizedSpaceFunctor_map]
          rfl
      _ = localizedSpaceFunctor.map ((r j).hom ≫ q j) z := by rw [h1 j]
      _ = _ := by rw [Functor.map_comp, TopCat.comp_app, hz, hw]
  let m' := fun j => (φA j).inv ≫ (r j).hom ≫ m j
  have hm' (Z : LocalizedCategory.{u, v, v} (K := K)) (j k : ι)
      (a : Z ⟶ localizationFunctor.obj (ofFullRecognition (A j)))
      (b : Z ⟶ localizationFunctor.obj (ofFullRecognition (A k)))
      (hab : a ≫ (E j).fullRecognitionLocalizedHom = b ≫ (E k).fullRecognitionLocalizedHom) :
      a ≫ m' j = b ≫ m' k := by
    have h := hm Z j k (a ≫ (φA j).inv ≫ (r j).hom) (b ≫ (φA k).inv ≫ (r k).hom) (by
      calc (a ≫ (φA j).inv ≫ (r j).hom) ≫ q j = a ≫ ((φA j).inv ≫ (r j).hom ≫ q j) := by
            simp only [Category.assoc]
        _ = (a ≫ (E j).fullRecognitionLocalizedHom) ≫ ψ.hom := by
            rw [hq' j, Category.assoc]
        _ = (b ≫ (E k).fullRecognitionLocalizedHom) ≫ ψ.hom := by rw [hab]
        _ = (b ≫ (φA k).inv ≫ (r k).hom) ≫ q k := by
            rw [Category.assoc, ← hq' k]; simp only [Category.assoc])
    simpa only [m', Category.assoc] using h
  obtain ⟨l', hl'⟩ := exists_hom_of_strongEtale_family hF hE hcov' m' hm'
  refine ⟨ψ.inv ≫ l', fun j => ?_⟩
  apply (cancel_epi ((φA j).inv ≫ (r j).hom)).mp
  calc ((φA j).inv ≫ (r j).hom) ≫ q j ≫ ψ.inv ≫ l'
      = ((φA j).inv ≫ (r j).hom ≫ q j) ≫ ψ.inv ≫ l' := by simp only [Category.assoc]
    _ = ((E j).fullRecognitionLocalizedHom ≫ ψ.hom) ≫ ψ.inv ≫ l' := by rw [hq' j]
    _ = (E j).fullRecognitionLocalizedHom ≫ l' := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = ((φA j).inv ≫ (r j).hom) ≫ m j := by rw [hl' j]; simp only [m', Category.assoc]

/-- Morphisms to any analytic space form a sheaf on the étale site, given descent along
finite étale spectrum-surjective maps of affinoid spaces. -/
theorem etaleHomSheaf_of_finiteEtaleAffinoidHomDescent
    (hF : FiniteEtaleAffinoidHomDescentStatement.{u, v}) : EtaleHomSheafStatement.{u, v} :=
  etaleHomSheaf_of_etaleCoverHomDescent
    (etaleCoverHomDescent_of_finiteEtaleAffinoidHomDescent.{u, v, v} hF)

end Transport

end Langlands.Analytic.SaturatedAtlasPresentation
