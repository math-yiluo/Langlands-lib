import Langlands.Geometry.Analytic.EtaleBaseChangeReduction
import Langlands.Geometry.Analytic.EtaleOpenDomains.Proof
import Langlands.Geometry.Analytic.FiniteEtaleAffinoidFactorization
import Langlands.Geometry.Analytic.FiniteEtaleSourceRecognition
import Langlands.Geometry.Analytic.FullRecognitionChartMorphisms
import Langlands.Geometry.Analytic.FullRecognitionIdempotence
import Langlands.Geometry.Analytic.LocalizedEtalePullbackProof

/-! # The affinoid factorization in finite étale source descent -/

noncomputable section

universe u v

namespace Langlands.Analytic.SaturatedAtlasPresentation

open _root_.CategoryTheory _root_.CategoryTheory.Limits Set
open PresentedAffinoidAlgebra

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

private theorem isPullback_of_chart_preimage
    {X Y : SaturatedAtlasPresentation.{u, v, v} K}
    (E : X.AnalyticDomain) (H : Y.AnalyticDomain) (P : X.presentation.atlas.Index)
    (q : localizationFunctor.obj X ⟶ localizationFunctor.obj Y)
    (r : localizationFunctor.obj (X.smallChartSpectrum P) ⟶ localizationFunctor.obj (X.domain E))
    (l : localizationFunctor.obj (X.smallChartSpectrum P) ⟶ localizationFunctor.obj (Y.domain H))
    (hr : r ≫ X.localizedDomainInclusion E = X.localizedSmallChart P)
    (hl : l ≫ Y.localizedDomainInclusion H = X.localizedSmallChart P ≫ q)
    (hpre : range (X.presentation.atlas.chart P) =
      E.carrier ∩ (localizedSpaceFunctor.map q) ⁻¹' H.carrier) :
    IsPullback r l (X.localizedDomainInclusion E ≫ q) (Y.localizedDomainInclusion H) := by
  let iE := X.localizedDomainInclusion E
  let iH := Y.localizedDomainInclusion H
  have hw : r ≫ iE ≫ q = l ≫ iH := by rw [← Category.assoc, hr, hl]
  have lift (c : PullbackCone (iE ≫ q) iH) :
      ∃ m : c.pt ⟶ localizationFunctor.obj (X.smallChartSpectrum P),
        m ≫ r = c.fst ∧ m ≫ l = c.snd := by
    obtain ⟨m, hm⟩ := X.exists_factor_localizedSmallChart (c.fst ≫ iE) P (fun z => by
      rw [hpre, Functor.map_comp, TopCat.comp_app]
      refine ⟨(localizedSpaceFunctor.map c.fst z).property, ?_⟩
      have h := ConcreteCategory.congr_hom (congrArg (localizedSpaceFunctor (K := K)).map
        c.condition) z
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
      change localizedSpaceFunctor.map q
        (localizedSpaceFunctor.map iE (localizedSpaceFunctor.map c.fst z)) =
        localizedSpaceFunctor.map iH (localizedSpaceFunctor.map c.snd z) at h
      change localizedSpaceFunctor.map q
        (localizedSpaceFunctor.map iE (localizedSpaceFunctor.map c.fst z)) ∈ H.carrier
      rw [h]
      exact (localizedSpaceFunctor.map c.snd z).property)
    have hmr : m ≫ r = c.fst := (cancel_mono iE).mp (by rw [Category.assoc, hr, hm])
    refine ⟨m, hmr, (cancel_mono iH).mp ?_⟩
    rw [Category.assoc, hl, ← Category.assoc, hm, Category.assoc, c.condition]
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw (fun c => (lift c).choose)
    (fun c => (lift c).choose_spec.1) (fun c => (lift c).choose_spec.2)
    (fun c m hm _ => (cancel_mono (X.localizedSmallChart P)).mp (by
      rw [← hr, ← Category.assoc, ← Category.assoc, hm, (lift c).choose_spec.1])))

end Langlands.Analytic.SaturatedAtlasPresentation

namespace Langlands.Analytic.AffinoidAtlasPresentation.StrongHom

open _root_.CategoryTheory _root_.CategoryTheory.Limits Set SaturatedAtlasPresentation
open IndexedAffinoidAtlas PresentedAffinoidAlgebra

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : AffinoidAtlasPresentation.{u, v, v} K}
  {q : StrongHom A.saturatedPresentation B.saturatedPresentation}
  {f : StrongHom B.saturatedPresentation C.saturatedPresentation}

attribute [local instance] recognizedChartSpectrum_small

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- Recognize the exact image of a composite chart using its affinoid
factorization through the inverse image domain of the target chart. -/
theorem exists_recognized_of_finiteEtale_source_factorization
    (hSheaf : EtaleHomSheafStatement.{u, v})
    {E : Set A.space} {V : Set B.space} {T : Set C.space}
    (hE : IsOpen E) (hV : IsOpen V) (hHaus : T2Space V)
    (hqEtale : etale ((ofFullRecognition A).localizedDomainInclusion
      ((ofFullRecognition A).openDomain E hE) ≫ q.fullRecognitionLocalizedHom))
    (hImage : q.baseMap '' E = V)
    (hc : (q.saturatedComp f A.atlas.saturatedAtlas_hasAllLocalDomains
      B.atlas.saturatedAtlas_hasAllLocalDomains).IsFiniteEtaleOver E T)
    (W : C.atlas.saturatedAtlas.RecognizedSubset) (hW : W.locus ⊆ T) :
    ∃ J : B.atlas.saturatedAtlas.RecognizedSubset,
      J.locus = q.baseMap '' E ∩ f.baseMap ⁻¹' W.locus := by
  let X := ofFullRecognition A
  let Y := ofFullRecognition B
  let Z := ofFullRecognition C
  let Q := q.fullRecognitionLocalizedHom
  let F := f.fullRecognitionLocalizedHom
  let c := q.saturatedComp f A.atlas.saturatedAtlas_hasAllLocalDomains
    B.atlas.saturatedAtlas_hasAllLocalDomains
  obtain ⟨P, hPW, hP, hPfin, hPet⟩ := hc.2 W hW
  let : Small.{v} (BanachSpectrum W.algebra) := recognizedChartSpectrum_small W
  let : Small.{v} (BanachSpectrum P.algebra) := recognizedChartSpectrum_small P
  change P.locus = E ∩ (fun x => f.baseMap (q.baseMap x)) ⁻¹' W.locus at hP
  let b := c.fullRecognitionPairs.pullback P W hPW
  let pInc := X.localizedSmallChart P
  let wInc := Z.localizedSmallChart W
  let D := X.openDomain E hE
  let H : Y.AnalyticDomain := Y.openDomain V hV ⊓ domainPreimage F (Z.chartDomain W)
  let iE := X.localizedDomainInclusion D
  let iH := Y.localizedDomainInclusion H
  have hH : H.carrier = V ∩ f.baseMap ⁻¹' W.locus := by
    change V ∩ (localizedSpaceFunctor.map F) ⁻¹' range W.chart = _
    rw [show localizedSpaceFunctor.map F = TopCat.ofHom f.baseMap from
      localizedSpaceFunctor_map_fullRecognition f, W.range_chart]
    rfl
  have hpre : range (X.presentation.atlas.chart P) =
      D.carrier ∩ (localizedSpaceFunctor.map Q) ⁻¹' H.carrier := by
    change range P.chart = E ∩ (localizedSpaceFunctor.map Q) ⁻¹' H.carrier
    rw [P.range_chart, hP, hH, show localizedSpaceFunctor.map Q = TopCat.ofHom q.baseMap from
      localizedSpaceFunctor_map_fullRecognition q]
    ext x
    exact ⟨fun hx => ⟨hx.1, hImage ▸ ⟨x, hx.1, rfl⟩, hx.2⟩,
      fun hx => ⟨hx.1, hx.2.2⟩⟩
  have hRange := (X.localizedSmallChart_range P).trans hpre
  obtain ⟨r, hr⟩ := exists_localizedDomainLift D pInc (fun z => by
    have hz : localizedSpaceFunctor.map pInc z ∈ range (localizedSpaceFunctor.map pInc) :=
      mem_range_self z
    rw [hRange] at hz
    exact hz.1)
  obtain ⟨l, hl⟩ := exists_localizedDomainLift H (pInc ≫ Q) (fun z => by
    have hz : localizedSpaceFunctor.map pInc z ∈ range (localizedSpaceFunctor.map pInc) :=
      mem_range_self z
    rw [hRange] at hz
    rw [Functor.map_comp, TopCat.comp_app]
    exact hz.2)
  obtain ⟨g, hg⟩ := Z.exists_factor_localizedSmallChart (iH ≫ F) W (fun z => by
    rw [Functor.map_comp, TopCat.comp_app, Y.localizedSpaceFunctor_map_localizedDomainInclusion,
      localizedSpaceFunctor_map_fullRecognition f]
    let z' : H.carrier := z
    have hz : z'.val ∈ V ∩ f.baseMap ⁻¹' W.locus := hH ▸ z'.property
    exact W.range_chart.symm ▸ hz.2)
  have hPull := isPullback_of_chart_preimage D H P Q r l hr hl hpre
  have he : etale l := by
    obtain ⟨_, _, _, hp, he⟩ := localizedEtalePullbackBaseChange (iE ≫ Q) iH hqEtale
    exact etale_snd_of_isPullback hp hPull he
  have hsurj : Function.Surjective (localizedSpaceFunctor.map l) := by
    intro z
    let z' : H.carrier := z
    have hz : z'.val ∈ V ∩ f.baseMap ⁻¹' W.locus := hH ▸ z'.property
    obtain ⟨a, ha, haz⟩ := hImage.symm ▸ hz.1
    have haP : a ∈ range (localizedSpaceFunctor.map pInc) := by
      rw [hRange]
      refine ⟨ha, ?_⟩
      change localizedSpaceFunctor.map Q a ∈ H.carrier
      rw [localizedSpaceFunctor_map_fullRecognition q]
      change q.baseMap a ∈ H.carrier
      rw [haz]
      exact z'.property
    obtain ⟨x, hx⟩ := haP
    refine ⟨x, Subtype.ext ?_⟩
    have hp := ConcreteCategory.congr_hom (congrArg (localizedSpaceFunctor (K := K)).map hl) x
    rw [Functor.map_comp, Functor.map_comp] at hp
    change localizedSpaceFunctor.map iH (localizedSpaceFunctor.map l x) =
      localizedSpaceFunctor.map Q (localizedSpaceFunctor.map pInc x) at hp
    rw [Y.localizedSpaceFunctor_map_localizedDomainInclusion, hx,
      localizedSpaceFunctor_map_fullRecognition q] at hp
    exact hp.trans haz
  have hTriangle : l ≫ g =
      SmallAffinoidSpectrum.localizedMapEquiv.{u, v} W.algebra P.algebra b := by
    apply (cancel_mono wInc).mp
    calc
      (l ≫ g) ≫ wInc = (l ≫ iH) ≫ F := by rw [Category.assoc, hg, Category.assoc]
      _ = pInc ≫ c.fullRecognitionLocalizedHom := by
        rw [hl, Category.assoc, fullRecognition_comp]
      _ = _ := localizedSmallChart_comp_fullRecognition c P W hPW
  have hHt : T2Space H.carrier :=
    @Topology.IsEmbedding.t2Space _ _ _ _ hHaus _ (Topology.IsEmbedding.inclusion
      (hH.trans_subset inter_subset_left))
  let model := SmallAffinoidSpectrum.finiteEtaleAffinoidModelOfEtaleFactorization
    (A := W.algebra) (B := P.algebra)
    hSheaf b hPfin hPet l he hsurj hHt g hTriangle
  let : Small.{v} (BanachSpectrum model.algebra) := model.small
  obtain ⟨J, hJ⟩ := exists_recognized_locus_of_affinoid_iso H model.algebra model.iso
  exact ⟨B.atlas.fullRecognitionIdempotenceIndex J,
    (B.atlas.fullRecognitionIdempotenceIndex_locus J).trans
      (hJ.trans (hH.trans (congrArg (· ∩ f.baseMap ⁻¹' W.locus) hImage.symm)))⟩

set_option backward.isDefEq.respectTransparency false in
/-- Apply the factorization to a finite surjective open restriction and
descend the finite étale coefficient maps on its recognized images. -/
theorem finiteEtaleOver_of_source_factorization
    (hSheaf : EtaleHomSheafStatement.{u, v})
    {E : Set A.space} {V : Set B.space} {T : Set C.space}
    (hE : IsOpen E) (hV : IsOpen V) (hHaus : T2Space V)
    (hqEtale : etale ((ofFullRecognition A).localizedDomainInclusion
      ((ofFullRecognition A).openDomain E hE) ≫ q.fullRecognitionLocalizedHom))
    (hImage : q.baseMap '' E = V) (hq : q.IsFiniteEtaleOver E V)
    (hc : (q.saturatedComp f A.atlas.saturatedAtlas_hasAllLocalDomains
      B.atlas.saturatedAtlas_hasAllLocalDomains).IsFiniteEtaleOver E T) :
    f.IsFiniteEtaleOver V T := by
  rw [← hImage]
  exact hq.of_comp_of_recognizedImages hE Subset.rfl hc
    (exists_recognized_of_finiteEtale_source_factorization hSheaf hE hV hHaus hqEtale hImage hc)

end Langlands.Analytic.AffinoidAtlasPresentation.StrongHom
