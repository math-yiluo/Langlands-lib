import Langlands.Geometry.Analytic.GroundFieldExtensionRetainedCharts
import Langlands.Geometry.Analytic.FibreProductConeAlignment
import Langlands.Geometry.Analytic.GroundFieldExtensionAtlasRefinement

/-! # Cone refinements aligned with retained fibre-product pair charts -/

noncomputable section

universe u u' v w

namespace Langlands.Analytic.FibreProduct.GroundFieldExtension

open Set Topology Filter AffinoidAtlasPresentation
open AffinoidAtlasPresentation.GroundFieldExtension (retainedPresentation retainedMap retainedMap_admissible_iff projection_pointMap)
open IndexedAffinoidAtlas.GroundFieldExtension (projection range_chart_subset_iff isLocallyRefiningSelection_extend)
open scoped Topology

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : AffinoidAtlasPresentation.{u, v, w} K}
  (f : CompatibleStrongHom A C) (g : CompatibleStrongHom B C)
  (L : Type u') [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  {T : AffinoidAtlasPresentation.{u', max u' w, max u' w} L}

local notation "Aₗ" => retainedPresentation K L A
local notation "Bₗ" => retainedPresentation K L B
local notation "Cₗ" => retainedPresentation K L C
local notation "F" => retainedMap K L f
local notation "G" => retainedMap K L g

private theorem range_extendedChart_preimage (i j : A.atlas.Index) (k : C.atlas.Index)
    (h : range (A.atlas.chart j) = range (A.atlas.chart i) ∩ f.baseMap ⁻¹' range (C.atlas.chart k)) :
    range ((Aₗ).atlas.chart (ULift.up j)) =
      range ((Aₗ).atlas.chart (ULift.up i)) ∩ (F).baseMap ⁻¹' range ((Cₗ).atlas.chart (ULift.up k)) := by
  ext x
  change x ∈ range ((IndexedAffinoidAtlas.GroundFieldExtension.chartSystem K L A.atlas).chart j) ↔ _
  have hj := IndexedAffinoidAtlas.GroundFieldExtension.range_chart K L A.atlas j
  have hi := IndexedAffinoidAtlas.GroundFieldExtension.range_chart K L A.atlas i
  have hk := IndexedAffinoidAtlas.GroundFieldExtension.range_chart K L C.atlas k
  have hr := Iff.of_eq (congrArg (fun S => x ∈ S) hj)
  have ht := Iff.of_eq (congrArg (fun S => x ∈ S) hi)
  have hw := Iff.of_eq (congrArg (fun S => (F).baseMap x ∈ S) hk)
  change (x ∈ range ((Aₗ).atlas.chart (ULift.up j)) ↔ _) at hr
  change (x ∈ range ((Aₗ).atlas.chart (ULift.up i)) ↔ _) at ht
  change ((F).baseMap x ∈ range ((Cₗ).atlas.chart (ULift.up k)) ↔ _) at hw
  refine hr.trans ?_
  change projection K L A.atlas x ∈ range (A.atlas.chart j) ↔ _
  rw [h]
  exact and_congr ht.symm ((Iff.of_eq (congrArg (fun z => z ∈ range (C.atlas.chart k))
    (projection_pointMap K L f.toStrongHom f.compatible x))).symm.trans hw.symm)

/-- The source charts whose cone images land in the two retained charts
of an original good fibre-product pair. -/
def alignedExtensionSourceCharts
    (left : CompatibleStrongHom A C) (right : CompatibleStrongHom B C)
    (coneLeft : CompatibleStrongHom T (Aₗ)) (coneRight : CompatibleStrongHom T (Bₗ))
    (i : T.atlas.Index) : Prop :=
  ∃ p ∈ goodPairs left right,
    coneLeft.baseMap '' range (T.atlas.chart i) ⊆ range ((Aₗ).atlas.chart (ULift.up p.val.1)) ∧
      coneRight.baseMap '' range (T.atlas.chart i) ⊆ range ((Bₗ).atlas.chart (ULift.up p.val.2))

private theorem alignedExtensionSourceCharts_refine_chart
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hT : T.atlas.HasAllLocalDomains) (hA : A.atlas.HasAllLocalDomains)
    (hB : B.atlas.HasAllLocalDomains)
    (hab : ∀ y : T.space, (F).baseMap (a.baseMap y) = (G).baseMap (b.baseMap y))
    (i : T.atlas.Index) (α : A.atlas.Index) (β : B.atlas.Index)
    (U : Set A.space) (V : Set B.space)
    (hU : IsOpen U) (hV : IsOpen V) (hUT : T2Space U) (hVT : T2Space V)
    (hαU : range (A.atlas.chart α) ⊆ U) (hβV : range (B.atlas.chart β) ⊆ V)
    (ha : a.baseMap '' range (T.atlas.chart i) ⊆ range ((Aₗ).atlas.chart (ULift.up α)))
    (hb : b.baseMap '' range (T.atlas.chart i) ⊆ range ((Bₗ).atlas.chart (ULift.up β))) :
    AtlasTopology.LocallyRefines (T.atlas.selectedChartFamily (alignedExtensionSourceCharts L f g a b))
      {range (T.atlas.chart i)} := by
  rintro S hS x hx
  rcases mem_singleton_iff.mp hS with rfl
  obtain ⟨k, hk₀⟩ := f.target_exists α
  obtain ⟨l, hl₀⟩ := g.target_exists β
  have hk := (retainedMap_admissible_iff K L f α k).mpr hk₀
  have hl := (retainedMap_admissible_iff K L g β l).mpr hl₀
  let h : CompatibleStrongHom T (Cₗ) := CompatibleStrongHom.comp (A := T) (B := (Aₗ)) (C := (Cₗ)) a (F)
  have he (y : T.space) : h.baseMap y = (G).baseMap (b.baseMap y) := hab y
  have hIk : h.baseMap '' range (T.atlas.chart i) ⊆ range ((Cₗ).atlas.chart (ULift.up k)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hk ⟨_, ha ⟨y, hy, rfl⟩, rfl⟩
  have hIl : h.baseMap '' range (T.atlas.chart i) ⊆ range ((Cₗ).atlas.chart (ULift.up l)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (he y).symm ▸ hl ⟨_, hb ⟨y, hy, rfl⟩, rfl⟩
  have hL := (AtlasTopology.isQuasinet_restrictedFamily_iff _ _).mp
    ((Cₗ).atlas.isNet_chartFamily.2 _ ⟨ULift.up k, rfl⟩ _ ⟨ULift.up l, rfl⟩)
  obtain ⟨σ, hfin, hs, hm, hn⟩ := hL _ (mem_singleton _) (h.baseMap x)
    ⟨hIk ⟨x, hx, rfl⟩, hIl ⟨x, hx, rfl⟩⟩
  let R := range (T.atlas.chart i)
  let δ : Set (Set T.space) := (fun W => R ∩ h.baseMap ⁻¹' W) '' σ
  have hδ : ⋃₀ δ = R ∩ h.baseMap ⁻¹' ⋃₀ σ := by
    ext y
    constructor
    · rintro ⟨_, ⟨W, hW, rfl⟩, hy⟩
      exact ⟨hy.1, W, hW, hy.2⟩
    · rintro ⟨hyR, W, hW, hyW⟩
      exact ⟨_, ⟨W, hW, rfl⟩, hyR, hyW⟩
  refine ⟨δ, hfin.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨W, hW, rfl⟩
    obtain ⟨m, hmW⟩ := hs hW
    change range ((Cₗ).atlas.chart m) = W at hmW
    have hmk : range ((Cₗ).atlas.chart m) ⊆ range ((Cₗ).atlas.chart (ULift.up k)) :=
      (hmW ▸ (hm W hW).1).trans inter_subset_left
    have hml : range ((Cₗ).atlas.chart m) ⊆ range ((Cₗ).atlas.chart (ULift.up l)) :=
      (hmW ▸ (hm W hW).1).trans inter_subset_right
    obtain ⟨c, hc⟩ := exists_chart_preimage (f := h) hT i hIk hmk
    obtain ⟨α', hα'⟩ := exists_chart_preimage (f := f) hA α hk₀
      ((range_chart_subset_iff K L C.atlas m.down k).mp hmk)
    obtain ⟨β', hβ'⟩ := exists_chart_preimage (f := g) hB β hl₀
      ((range_chart_subset_iff K L C.atlas m.down l).mp hml)
    let p : PairIndex f g := ⟨(α', β'), m.down, ⟨by
      rintro _ ⟨y, hy, rfl⟩
      rw [hα'] at hy
      exact hy.2, by
      rintro _ ⟨y, hy, rfl⟩
      rw [hβ'] at hy
      exact hy.2⟩⟩
    have hp : p ∈ goodPairs f g :=
      ⟨U, V, hU, hV, hUT, hVT, hα'.symm ▸ inter_subset_left.trans hαU,
        hβ'.symm ▸ inter_subset_left.trans hβV⟩
    have hαL := range_extendedChart_preimage f L α α' m.down hα'
    have hβL := range_extendedChart_preimage g L β β' m.down hβ'
    have hca : a.baseMap '' range (T.atlas.chart c) ⊆ range ((Aₗ).atlas.chart (ULift.up p.val.1)) := by
      rintro _ ⟨y, hy, rfl⟩
      have hy' : y ∈ R ∩ h.baseMap ⁻¹' range ((Cₗ).atlas.chart m) := hc ▸ hy
      have ha' : a.baseMap y ∈
          range ((Aₗ).atlas.chart (ULift.up α)) ∩ (F).baseMap ⁻¹' range ((Cₗ).atlas.chart m) :=
        ⟨ha ⟨y, hy'.1, rfl⟩, hy'.2⟩
      exact hαL.symm ▸ ha'
    have hcb : b.baseMap '' range (T.atlas.chart c) ⊆ range ((Bₗ).atlas.chart (ULift.up p.val.2)) := by
      rintro _ ⟨y, hy, rfl⟩
      have hy' : y ∈ R ∩ h.baseMap ⁻¹' range ((Cₗ).atlas.chart m) := hc ▸ hy
      have hb' : b.baseMap y ∈
          range ((Bₗ).atlas.chart (ULift.up β)) ∩ (G).baseMap ⁻¹' range ((Cₗ).atlas.chart m) := by
        refine ⟨hb ⟨y, hy'.1, rfl⟩, ?_⟩
        change (G).baseMap (b.baseMap y) ∈ range ((Cₗ).atlas.chart m)
        exact he y ▸ hy'.2
      exact hβL.symm ▸ hb'
    refine ⟨⟨c, p, hp, hca, hcb⟩, ?_⟩
    exact hc.trans (congrArg (fun S => R ∩ h.baseMap ⁻¹' S) hmW)
  · rintro _ ⟨W, hW, rfl⟩
    exact ⟨inter_subset_left, hx, (hm W hW).2⟩
  · rw [hδ]
    have ht : Tendsto h.baseMap (𝓝[R] x)
        (𝓝[range ((Cₗ).atlas.chart (ULift.up k)) ∩ range ((Cₗ).atlas.chart (ULift.up l))] (h.baseMap x)) :=
      h.baseMap.continuous.continuousWithinAt.tendsto_nhdsWithin
        (fun y hy => ⟨hIk ⟨y, hy, rfl⟩, hIl ⟨y, hy, rfl⟩⟩)
    exact Filter.inter_mem self_mem_nhdsWithin (ht hn)

private theorem liftedSelection_locallyRefining
    {D : AffinoidAtlasPresentation.{u, v, w} K} {P : D.atlas.Index → Prop}
    (h : (IndexedAffinoidAtlas.GroundFieldExtension.atlas K L D.atlas).IsLocallyRefiningSelection P) :
    (retainedPresentation K L D).atlas.IsLocallyRefiningSelection (P ∘ ULift.down) := by
  let d := IndexedAffinoidAtlas.GroundFieldExtension.atlas K L D.atlas
  have he : (retainedPresentation K L D).atlas.selectedChartFamily (P ∘ ULift.down) =
      d.selectedChartFamily P := by
    ext S
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.val.down, i.property⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨ULift.up i.val, i.property⟩, rfl⟩
  have hc := d.reindexed_chartFamily (Equiv.ulift : ULift.{max u' w} d.Index ≃ d.Index)
  exact Eq.mpr (congrArg₂ AtlasTopology.LocallyRefines he hc) h

/-- The retained original good pairs give a finite relative local source
refinement for every complete compatible cone after scalar extension. -/
theorem alignedExtensionSourceCharts_locallyRefining
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hT : T.atlas.HasAllLocalDomains) (hA : A.atlas.HasAllLocalDomains)
    (hB : B.atlas.HasAllLocalDomains)
    (hab : ∀ y : T.space, (F).baseMap (a.baseMap y) = (G).baseMap (b.baseMap y)) :
    T.atlas.IsLocallyRefiningSelection (alignedExtensionSourceCharts L f g a b) := by
  classical
  let PA := A.atlas.HasOpenHausdorffContainer
  let PB := B.atlas.HasOpenHausdorffContainer
  have hPA := isLocallyRefiningSelection_extend K L A.atlas (A.atlas.hasOpenHausdorffContainer_locallyRefining hA)
  have hPB := isLocallyRefiningSelection_extend K L B.atlas (B.atlas.hasOpenHausdorffContainer_locallyRefining hB)
  have hSA := a.toStrongHom.sourceSelectionForTarget_locallyRefining hT (PA ∘ ULift.down)
    (liftedSelection_locallyRefining L hPA)
  have hSB := b.toStrongHom.sourceSelectionForTarget_locallyRefining hT (PB ∘ ULift.down)
    (liftedSelection_locallyRefining L hPB)
  have hdSA : T.atlas.IsDownwardClosedSelection (a.toStrongHom.sourceSelectionForTarget (PA ∘ ULift.down)) := by
    rintro i j hij ⟨k, hk, hkj⟩
    exact ⟨k, hk, (image_mono hij).trans hkj⟩
  refine (hSA.and hSB hdSA).trans ?_
  rintro _ ⟨i, rfl⟩ x hx
  exact i.property.1.elim fun α ha => i.property.2.elim fun β hb =>
    ha.1.elim fun U hU => hb.1.elim fun V hV =>
      alignedExtensionSourceCharts_refine_chart f g L a b hT hA hB hab i.val α.down β.down U V
        hU.1 hV.1 hU.2.1 hV.2.1 hU.2.2 hV.2.2 ha.2 hb.2 _ (mem_singleton _) x hx

end Langlands.Analytic.FibreProduct.GroundFieldExtension
