import Langlands.Geometry.Analytic.FiniteEtaleChartGluing
import Langlands.Geometry.Analytic.FiniteEtaleAffinoidHomDescentGoodTargetStatement

/-! # Descent along finite étale affinoid covers into targets with chart neighbourhoods -/

noncomputable section

universe u v

namespace Langlands.Analytic.SaturatedAtlasPresentation

open _root_.CategoryTheory Set PresentedAffinoidAlgebra
open scoped Topology

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- If every point of `T` has a chart that is a neighbourhood of it, then every point `x` of
`M(A)` has an open neighbourhood `W` and a chart `e` of `T` such that `g` maps the preimage
of `W` in `M(B)` into `e`. -/
theorem exists_isOpen_of_chart_mem_nhds {A B : PresentedAffinoidAlgebra K}
    [Small.{v} (BanachSpectrum A)] [Small.{v} (BanachSpectrum B)]
    (f : BoundedAlgHom K A B) (hf : f.IsFiniteBanach)
    (hsurj : Function.Surjective (BanachSpectrum.comap f.toBoundedRingHom))
    (T : SaturatedAtlasPresentation.{u, v, v} K)
    (hT : ∀ t : T.presentation.space,
      ∃ e : T.presentation.atlas.Index, range (T.presentation.atlas.chart e) ∈ 𝓝 t)
    (g : localizationFunctor.obj (SmallAffinoidSpectrum.saturated.{u, v} B) ⟶
      localizationFunctor.obj T)
    (hg : ∀ (Z : LocalizedCategory.{u, v, v} (K := K))
      (a b : Z ⟶ localizationFunctor.obj (SmallAffinoidSpectrum.saturated.{u, v} B)),
      a ≫ localizationFunctor.map (SmallAffinoidSpectrum.map f) =
          b ≫ localizationFunctor.map (SmallAffinoidSpectrum.map f) → a ≫ g = b ≫ g)
    (x : (SmallAffinoidSpectrum.saturated.{u, v} A).presentation.space) :
    ∃ W : Set (SmallAffinoidSpectrum.saturated.{u, v} A).presentation.space,
      IsOpen W ∧ x ∈ W ∧ ∃ e : T.presentation.atlas.Index,
        ∀ y : (SmallAffinoidSpectrum.saturated.{u, v} B).presentation.space,
          (SmallAffinoidSpectrum.map f).baseMap y ∈ W →
            localizedSpaceFunctor.map g y ∈ range (T.presentation.atlas.chart e) := by
  have : CompactSpace (SmallAffinoidSpectrum.saturated.{u, v} B).presentation.space :=
    (SmallAffinoidSpectrum.spectrumHomeomorph.{u, v} B).compactSpace
  have : T2Space (SmallAffinoidSpectrum.saturated.{u, v} A).presentation.space :=
    (SmallAffinoidSpectrum.spectrumHomeomorph.{u, v} A).symm.isEmbedding.t2Space
  obtain ⟨s, rfl⟩ := (SmallAffinoidSpectrum.spectrumHomeomorph.{u, v} A).surjective x
  obtain ⟨s', hs'⟩ := hsurj s
  let y₀ : (SmallAffinoidSpectrum.saturated.{u, v} B).presentation.space :=
    SmallAffinoidSpectrum.spectrumHomeomorph.{u, v} B s'
  have hy₀ : (SmallAffinoidSpectrum.map f).baseMap y₀ =
      SmallAffinoidSpectrum.spectrumHomeomorph.{u, v} A s :=
    (SmallAffinoidSpectrum.map_spectrumHomeomorph.{u, v} f s').trans
      (congrArg (SmallAffinoidSpectrum.spectrumHomeomorph.{u, v} A) hs')
  obtain ⟨e, he⟩ := hT (localizedSpaceFunctor.map g y₀)
  let O := interior (range (T.presentation.atlas.chart e))
  have hgc : Continuous (fun y : (SmallAffinoidSpectrum.saturated.{u, v} B).presentation.space =>
      localizedSpaceFunctor.map g y) := (localizedSpaceFunctor.map g).hom.continuous
  have hπc : Continuous (SmallAffinoidSpectrum.map f).baseMap :=
    (SmallAffinoidSpectrum.map f).baseMap.continuous
  let C := ((fun y : (SmallAffinoidSpectrum.saturated.{u, v} B).presentation.space =>
      localizedSpaceFunctor.map g y) ⁻¹' O)ᶜ
  have hC : IsCompact C := (isOpen_interior.preimage hgc).isClosed_compl.isCompact
  have hπC : IsClosed ((SmallAffinoidSpectrum.map f).baseMap '' C) := (hC.image hπc).isClosed
  refine ⟨((SmallAffinoidSpectrum.map f).baseMap '' C)ᶜ, hπC.isOpen_compl, ?_, e, ?_⟩
  · rintro ⟨y, hyC, hy⟩
    apply hyC
    change localizedSpaceFunctor.map g y ∈ O
    rw [map_eq_of_baseMap_eq f hf g hg y y₀ (hy.trans hy₀.symm)]
    exact mem_interior_iff_mem_nhds.2 he
  · intro y hy
    by_contra hne
    exact hy ⟨y, fun hyO => hne (interior_subset hyO), rfl⟩

/-- If every point of `T` has a chart that is a neighbourhood of it, then the charts of `M(A)`
over whose preimage `g` lands in a single chart of `T` locally refine `M(A)`. -/
theorem locallyRefines_goodBaseChart_of_chart_mem_nhds {A B : PresentedAffinoidAlgebra K}
    [Small.{v} (BanachSpectrum A)] [Small.{v} (BanachSpectrum B)]
    (f : BoundedAlgHom K A B) (hf : f.IsFiniteBanach)
    (hsurj : Function.Surjective (BanachSpectrum.comap f.toBoundedRingHom))
    (T : SaturatedAtlasPresentation.{u, v, v} K)
    (hT : ∀ t : T.presentation.space,
      ∃ e : T.presentation.atlas.Index, range (T.presentation.atlas.chart e) ∈ 𝓝 t)
    (g : localizationFunctor.obj (SmallAffinoidSpectrum.saturated.{u, v} B) ⟶
      localizationFunctor.obj T)
    (hg : ∀ (Z : LocalizedCategory.{u, v, v} (K := K))
      (a b : Z ⟶ localizationFunctor.obj (SmallAffinoidSpectrum.saturated.{u, v} B)),
      a ≫ localizationFunctor.map (SmallAffinoidSpectrum.map f) =
          b ≫ localizationFunctor.map (SmallAffinoidSpectrum.map f) → a ≫ g = b ≫ g) :
    AtlasTopology.LocallyRefines
      (range fun c : {c // GoodBaseChart f T g c} =>
        range ((SmallAffinoidSpectrum.saturated.{u, v} A).presentation.atlas.chart c.val))
      {univ} := by
  rintro _ rfl x -
  obtain ⟨W, hWo, hxW, e, he⟩ := exists_isOpen_of_chart_mem_nhds f hf hsurj T hT g hg x
  obtain ⟨σ, hσf, hσs, hσm, hσn⟩ := (AtlasTopology.isQuasinet_restrictedFamily_iff _ _).1
    ((SmallAffinoidSpectrum.saturated.{u, v} A).hasAllLocalDomains.isOriginalChartDomain_of_isOpen
      hWo) W (mem_singleton W) x hxW
  refine ⟨σ, hσf, ?_, fun V hV => ⟨subset_univ V, (hσm V hV).2⟩, ?_⟩
  · intro V hV
    obtain ⟨c, rfl⟩ := hσs hV
    exact ⟨⟨c, e, fun y hy => he y ((hσm _ hV).1 hy)⟩, rfl⟩
  · rw [nhdsWithin_univ]
    rw [hWo.nhdsWithin_eq hxW] at hσn
    exact hσn

/-- Descent along a finite Banach, algebraically finite étale, spectrum-surjective map
`f : A → B` into a target `T` every point of which has a chart that is a neighbourhood of it:
every localized map `g : M(B) ⟶ T` equalizing all pairs identified by `M(f)` factors as
`M(f) ≫ h` (Berkovich 1993, Proposition 4.1.3, for good spaces). -/
theorem exists_hom_of_finiteEtale_of_chart_mem_nhds {A B : PresentedAffinoidAlgebra K}
    [Small.{v} (BanachSpectrum A)] [Small.{v} (BanachSpectrum B)]
    (f : BoundedAlgHom K A B) (hf : f.IsFiniteBanach) (he : f.AlgebraicallyFiniteEtale)
    (hsurj : Function.Surjective (BanachSpectrum.comap f.toBoundedRingHom))
    (T : SaturatedAtlasPresentation.{u, v, v} K)
    (hT : ∀ t : T.presentation.space,
      ∃ e : T.presentation.atlas.Index, range (T.presentation.atlas.chart e) ∈ 𝓝 t)
    (g : localizationFunctor.obj (SmallAffinoidSpectrum.saturated.{u, v} B) ⟶
      localizationFunctor.obj T)
    (hg : ∀ (Z : LocalizedCategory.{u, v, v} (K := K))
      (a b : Z ⟶ localizationFunctor.obj (SmallAffinoidSpectrum.saturated.{u, v} B)),
      a ≫ localizationFunctor.map (SmallAffinoidSpectrum.map f) =
          b ≫ localizationFunctor.map (SmallAffinoidSpectrum.map f) → a ≫ g = b ≫ g) :
    ∃ h : localizationFunctor.obj (SmallAffinoidSpectrum.saturated.{u, v} A) ⟶
        localizationFunctor.obj T,
      localizationFunctor.map (SmallAffinoidSpectrum.map f) ≫ h = g :=
  exists_hom_of_finiteEtale_of_locallyRefines f hf he hsurj T g hg
    (locallyRefines_goodBaseChart_of_chart_mem_nhds f hf hsurj T hT g hg)

/-- Finite étale descent of morphisms into targets with chart neighbourhoods. -/
theorem finiteEtaleAffinoidHomDescentGoodTarget :
    FiniteEtaleAffinoidHomDescentGoodTargetStatement.{u, v} := by
  intro K _ _ _ A B _ _ f hf he hsurj T hT g hg
  exact exists_hom_of_finiteEtale_of_chart_mem_nhds f hf he hsurj T hT g hg

end Langlands.Analytic.SaturatedAtlasPresentation
