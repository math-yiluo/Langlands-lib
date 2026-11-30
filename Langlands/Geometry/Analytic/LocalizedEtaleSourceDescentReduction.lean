import Langlands.Geometry.Analytic.EtalePointFaithfulness.FibreIsolation
import Langlands.Geometry.Analytic.FiniteEtaleOverSourceFactorization
import Langlands.Geometry.Analytic.LocalizedEtaleSourceDescentStatement
import Langlands.Geometry.Analytic.EtaleSite
import Langlands.Geometry.Analytic.SaturatedEtaleFractions

/-! # Source descent of étaleness from the étale Hom sheaf property -/

noncomputable section

universe u v w

namespace Langlands.Analytic

open _root_.CategoryTheory Set Filter
open scoped Topology

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace AffinoidAtlasPresentation.StrongHom

open SaturatedAtlasPresentation

variable {A B C : AffinoidAtlasPresentation.{u, v, w} K}

/-- Let `g` be finite from `E` to `T`, let `D` be open, and let `z ∈ T` have its
whole fibre in `E` inside `D`. Then a smaller open neighborhood `T'` of `z` has its
whole preimage in `E` inside `D`. Finite maps are closed near `z`: the images of
the compact sets `(E ∩ g⁻¹ W) \ D`, for finitely many recognized `W` around `z`
inside a Hausdorff neighborhood, are closed there and miss `z`. -/
theorem IsFiniteOver.exists_open_preimage_subset
    {g : StrongHom A.saturatedPresentation B.saturatedPresentation}
    {E : Set A.space} {T : Set B.space} (hg : g.IsFiniteOver E T) (hT : IsOpen T)
    {D : Set A.space} (hD : IsOpen D) {z : B.space} (hz : z ∈ T)
    (hfib : ∀ p ∈ E, g.baseMap p = z → p ∈ D) :
    ∃ T' : Set B.space, IsOpen T' ∧ z ∈ T' ∧ T' ⊆ T ∧ E ∩ g.baseMap ⁻¹' T' ⊆ D := by
  classical
  obtain ⟨H, hH, hHt⟩ := B.atlas.locallyHausdorff z
  let := hHt
  obtain ⟨I, hIfin, hIprop, hIN⟩ := B.atlas.exists_finite_recognized_nhds_subset z
    (interior H ∩ T) (Filter.inter_mem (interior_mem_nhds.2 hH) (hT.mem_nhds hz))
  have key : ∀ W ∈ I, ∃ t : Set B.space, IsClosed t ∧ z ∉ t ∧
      ∀ p ∈ E, g.baseMap p ∈ W.locus → p ∉ D → g.baseMap p ∈ t := by
    intro W hW
    obtain ⟨P, -, hP, -⟩ := hg.2 W ((hIprop W hW).2.trans inter_subset_right)
    have hPc : IsCompact (E ∩ g.baseMap ⁻¹' W.locus) :=
      hP ▸ isCompact_iff_compactSpace.2 inferInstance
    have hKc : IsCompact (g.baseMap '' ((E ∩ g.baseMap ⁻¹' W.locus) \ D)) :=
      (hPc.diff hD).image g.baseMap.continuous
    have hKH : g.baseMap '' ((E ∩ g.baseMap ⁻¹' W.locus) \ D) ⊆ H := by
      rintro _ ⟨p, ⟨⟨-, hpW⟩, -⟩, rfl⟩
      exact interior_subset ((hIprop W hW).2 hpW).1
    obtain ⟨t, ht, htH⟩ := @exists_isClosed_inter_eq_of_isCompact _ _ H hHt _ hKc hKH
    refine ⟨t, ht, fun hzt => ?_, fun p hpE hpW hpD => ?_⟩
    · have hzK : z ∈ t ∩ H := ⟨hzt, mem_of_mem_nhds hH⟩
      rw [htH] at hzK
      obtain ⟨p, ⟨⟨hpE, -⟩, hpD⟩, hpz⟩ := hzK
      exact hpD (hfib p hpE hpz)
    · have hpK : g.baseMap p ∈ t ∩ H := by
        rw [htH]
        exact ⟨p, ⟨⟨hpE, hpW⟩, hpD⟩, rfl⟩
      exact hpK.1
  choose! t ht hzt hpt using key
  refine ⟨interior (⋃ W ∈ I, W.locus) ∩ T ∩ ⋂ W ∈ I, (t W)ᶜ, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_interior.inter hT).inter
      (hIfin.isOpen_biInter fun W hW => (ht W hW).isOpen_compl)
  · exact ⟨⟨mem_interior_iff_mem_nhds.2 hIN, hz⟩, mem_iInter₂.2 fun W hW => hzt W hW⟩
  · exact fun _ h => h.1.2
  · rintro p ⟨hpE, ⟨hpU, -⟩, hpt'⟩
    by_contra hpD
    obtain ⟨W, hW, hpW⟩ := mem_iUnion₂.1 (interior_subset hpU)
    exact (mem_iInter₂.1 hpt' W hW) (hpt W hW p hpE hpW hpD)

variable {A B C : AffinoidAtlasPresentation.{u, v, v} K} in
/-- Suppose `q` and its composite with `f` are étale over all pieces.
The étale Hom sheaf property implies that `f` is étale over all pieces
at every point in the image of `q`. -/
theorem isEtaleAtAllPieces_of_etaleHomSheaf
    (hSheaf : SaturatedAtlasPresentation.EtaleHomSheafStatement.{u, v})
    {q : StrongHom A.saturatedPresentation B.saturatedPresentation}
    {f : StrongHom B.saturatedPresentation C.saturatedPresentation}
    (hq : q.IsEtaleAllPieces)
    (hc : (q.saturatedComp f A.atlas.saturatedAtlas_hasAllLocalDomains
      B.atlas.saturatedAtlas_hasAllLocalDomains).IsEtaleAllPieces) (y : A.space) :
    f.IsEtaleAtAllPieces (q.baseMap y) := by
  classical
  let c := q.saturatedComp f A.atlas.saturatedAtlas_hasAllLocalDomains
    B.atlas.saturatedAtlas_hasAllLocalDomains
  -- A finite étale model of the composite at `y`, and the finite fibre through `y`.
  obtain ⟨E₀, T₀, hE₀, hT₀, hyE₀, hc₀⟩ := strongEtaleLocallyFiniteEtale A C c hc y
  have hzT₀ : c.baseMap y ∈ T₀ := hc₀.1 ⟨y, hyE₀, rfl⟩
  obtain ⟨I, -, hI, hIN⟩ :=
    C.atlas.exists_finite_recognized_nhds_subset (c.baseMap y) T₀ (hT₀.mem_nhds hzT₀)
  obtain ⟨W, hWI, -⟩ := Set.mem_iUnion₂.1 (mem_of_mem_nhds hIN)
  have hF := hc₀.isFiniteOver.finite_fibre W (hI W hWI).2 (hI W hWI).1
  let : T1Space A.space := t1Space_of_locallyHausdorff A.atlas.locallyHausdorff
  let F : Set A.space := (E₀ ∩ c.baseMap ⁻¹' {c.baseMap y}) \ {y}
  have hFc : IsClosed F := hF.sdiff.isClosed
  have hyF : y ∉ F := fun h => h.2 rfl
  -- A finite étale model of `q` at `y` and a Hausdorff neighborhood of `q y`.
  obtain ⟨D, U, hD, hU, hyD, hqD⟩ := strongEtaleLocallyFiniteEtale A B q hq y
  obtain ⟨Hx, hHx, hHxT⟩ := B.atlas.locallyHausdorff (q.baseMap y)
  have hG : D ∩ Fᶜ ∩ q.baseMap ⁻¹' interior Hx ∈ 𝓝 y :=
    Filter.inter_mem (Filter.inter_mem (hD.mem_nhds hyD) (hFc.isOpen_compl.mem_nhds hyF))
      (q.baseMap.continuous.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hHx))
  -- Shrink the composite so that `y` is alone in its fibre, then `q` inside it.
  obtain ⟨E₁, T₁, hE₁, hT₁, hyE₁, hE₁G, hE₁E₀, -, hc₁⟩ :=
    hc₀.isFiniteOver.exists_small hE₀ hT₀ hyE₀ hG
  obtain ⟨D₁, U₁, hD₁, hU₁, hyD₁, hD₁E₁, -, -, hq₁⟩ :=
    hqD.isFiniteOver.exists_small hD hU hyD (hE₁.mem_nhds hyE₁)
  have hfib : ∀ p ∈ E₁, c.baseMap p = c.baseMap y → p ∈ D₁ := by
    intro p hp hpz
    by_contra hpD₁
    have hpy : p ≠ y := fun h => hpD₁ (h ▸ hyD₁)
    exact (hE₁G hp).1.2 ⟨⟨hE₁E₀ hp, hpz⟩, hpy⟩
  have hzT₁ : c.baseMap y ∈ T₁ := hc₁.1 ⟨y, hyE₁, rfl⟩
  obtain ⟨T₂, hT₂, hzT₂, hT₂T₁, hsub⟩ :=
    hc₁.exists_open_preimage_subset hT₁ hD₁ hzT₁ hfib
  -- The saturated source `E₂` and its image `V`.
  let E₂ := E₁ ∩ c.baseMap ⁻¹' T₂
  have hE₂ : IsOpen E₂ := hE₁.inter (hT₂.preimage c.baseMap.continuous)
  have hyE₂ : y ∈ E₂ := ⟨hyE₁, hzT₂⟩
  have hcE₂ : c.IsFiniteEtaleOver E₂ T₂ := hc.isFiniteEtaleOver hE₂ (hc₁.restrictTarget hT₂T₁)
  let U₂ := U₁ ∩ f.baseMap ⁻¹' T₂
  have hE₂eq : D₁ ∩ q.baseMap ⁻¹' U₂ = E₂ := by
    ext p
    constructor
    · rintro ⟨hpD₁, -, hpT₂⟩
      exact ⟨hD₁E₁ hpD₁, hpT₂⟩
    · intro hp
      have hpD₁ := hsub hp
      exact ⟨hpD₁, hq₁.1 ⟨p, hpD₁, rfl⟩, hp.2⟩
  have hqE₂ : q.IsFiniteOver E₂ U₂ := hE₂eq ▸ hq₁.restrictTarget inter_subset_left
  let V := q.baseMap '' E₂
  have hV : IsOpen V := hq.isOpenMap _ hE₂
  have hE₂V : E₂ ∩ q.baseMap ⁻¹' V = E₂ := inter_eq_left.2 fun p hp => ⟨p, hp, rfl⟩
  have hqV : q.IsFiniteEtaleOver E₂ V :=
    hq.isFiniteEtaleOver hE₂ (hE₂V ▸ hqE₂.restrictTarget hqE₂.1)
  have hVH : V ⊆ Hx := by
    rintro _ ⟨p, hp, rfl⟩
    exact interior_subset (hE₁G hp.1).2
  let := hHxT
  have hVT : T2Space V :=
    @Topology.IsEmbedding.t2Space _ _ _ _ hHxT _ (Topology.IsEmbedding.inclusion hVH)
  have hqEtale : etale ((ofFullRecognition A).localizedDomainInclusion
      ((ofFullRecognition A).openDomain E₂ hE₂) ≫ q.fullRecognitionLocalizedHom) :=
    etale_comp (etale_openDomain_fullRecognition A E₂ hE₂)
      ((etale_fullRecognition_iff q).2 hq)
  have hfV : f.IsFiniteEtaleOver V T₂ :=
    finiteEtaleOver_of_source_factorization (q := q) (f := f) (E := E₂)
      hSheaf hE₂ hV hVT hqEtale rfl hqV hcE₂
  exact IsLocallyFiniteEtaleAt.isEtaleAtAllPieces ⟨V, T₂, hV, hT₂, ⟨y, hyE₂, rfl⟩, hfV⟩

end AffinoidAtlasPresentation.StrongHom

namespace SaturatedAtlasPresentation

open AffinoidAtlasPresentation

section Saturated

variable {A' B C : SaturatedAtlasPresentation.{u, v, v} K}

/-- Pointwise source descent for saturated presentations. If `j` and `j ≫ f`
are strongly étale, then the canonical saturation extension of `f` is étale over
all pieces at every point in the image of `j`. -/
theorem isEtaleAtAllPieces_of_strongEtale_comp
    (hSheaf : EtaleHomSheafStatement.{u, v})
    {j : A' ⟶ B} {f : B ⟶ C} (hj : strongEtale j) (hjf : strongEtale (j ≫ f))
    (y : A'.presentation.space) :
    (((compatibleFunctor ⋙ CompatibleAtlasPresentation.saturationFunctor).map f) :
      StrongHom B.presentation.saturatedPresentation
        C.presentation.saturatedPresentation).IsEtaleAtAllPieces (j.baseMap y) := by
  let F := compatibleFunctor ⋙ CompatibleAtlasPresentation.saturationFunctor (K := K)
  have hcomp : (F.map j).saturatedComp (F.map f)
      A'.presentation.atlas.saturatedAtlas_hasAllLocalDomains
      B.presentation.atlas.saturatedAtlas_hasAllLocalDomains = F.map (j ≫ f) :=
    (F.map_comp j f).symm
  have hc : ((F.map j).saturatedComp (F.map f)
      A'.presentation.atlas.saturatedAtlas_hasAllLocalDomains
      B.presentation.atlas.saturatedAtlas_hasAllLocalDomains).IsEtaleAllPieces := by
    rw [hcomp]
    exact hjf
  exact StrongHom.isEtaleAtAllPieces_of_etaleHomSheaf hSheaf hj hc y

end Saturated

/-- Pointwise source descent along an actual right fraction. Let `ψ` be an étale
right fraction to `X'` and let `f : X' ⟶ B` be an actual map whose composite with
`ψ` is étale. Then the canonical saturation extension of `f` is étale over all
pieces at the image of every point under `ψ`. -/
theorem isEtaleAtAllPieces_of_rightFraction_etale_comp
    (hSheaf : EtaleHomSheafStatement.{u, v})
    {A' X' B : SaturatedAtlasPresentation.{u, v, v} K}
    (ψ : (quasiIsomorphisms (K := K)).RightFraction A' X') (f : X' ⟶ B)
    (hg : etale (localizedRightFraction ψ))
    (hgf : etale (localizedRightFraction ψ ≫ localizationFunctor.map f))
    (x : A'.presentation.space) :
    (((compatibleFunctor ⋙ CompatibleAtlasPresentation.saturationFunctor).map f) :
      StrongHom X'.presentation.saturatedPresentation
        B.presentation.saturatedPresentation).IsEtaleAtAllPieces
        (ψ.f.baseMap (ψ.hs.inverseBaseMap x)) := by
  rw [← localizedFractionEtale_eq_etale] at hg hgf
  have h₁ : strongEtale ψ.f :=
    (fractionEtale_localizedRightFraction_iff ψ).1 ((localizedFractionEtale_iff _).1 hg)
  let ψ' : (quasiIsomorphisms (K := K)).RightFraction A' B := ⟨ψ.s, ψ.hs, ψ.f ≫ f⟩
  have hψ' : localizedRightFraction ψ ≫ localizationFunctor.map f =
      localizedRightFraction ψ' := by
    change ((localizedQuasiIso ψ.s ψ.hs).inv ≫ localizationFunctor.map ψ.f) ≫
      localizationFunctor.map f =
        (localizedQuasiIso ψ.s ψ.hs).inv ≫ localizationFunctor.map (ψ.f ≫ f)
    rw [Category.assoc, Functor.map_comp]
  have h₂ : strongEtale (ψ.f ≫ f) :=
    (fractionEtale_localizedRightFraction_iff ψ').1
      ((localizedFractionEtale_iff _).1 (hψ' ▸ hgf))
  exact isEtaleAtAllPieces_of_strongEtale_comp hSheaf h₁ h₂ _

/-- Pointwise source descent in the localized category. Let `g` be an étale
localized arrow to a presented object `X'` and let `f : X' ⟶ B` be an actual map
with `g ≫ f` étale. Then the canonical saturation extension of `f` is étale over
all pieces at every point in the image of `g`. -/
theorem isEtaleAtAllPieces_of_localized_etale_comp
    (hSheaf : EtaleHomSheafStatement.{u, v})
    {X' B : SaturatedAtlasPresentation.{u, v, v} K} {U : LocalizedCategory.{u, v, v} (K := K)}
    (g : U ⟶ localizationFunctor.obj X') (f : X' ⟶ B) (hg : etale g)
    (hgf : etale (g ≫ localizationFunctor.map f)) (x : localizedSpaceFunctor.obj U) :
    (((compatibleFunctor ⋙ CompatibleAtlasPresentation.saturationFunctor).map f) :
      StrongHom X'.presentation.saturatedPresentation
        B.presentation.saturatedPresentation).IsEtaleAtAllPieces
        (localizedSpaceFunctor.map g x) := by
  obtain ⟨A', rfl⟩ := localizedObjectEquiv.surjective U
  obtain ⟨ψ, rfl⟩ := exists_localizedRightFraction g
  have h := isEtaleAtAllPieces_of_rightFraction_etale_comp hSheaf ψ f hg hgf x
  have heq : localizedSpaceFunctor.map (localizedRightFraction ψ) x =
      ψ.f.baseMap (ψ.hs.inverseBaseMap x) := by
    rw [localizedSpaceFunctor_map_rightFraction]
    rfl
  suffices hs : ∀ y : X'.presentation.space, y = ψ.f.baseMap (ψ.hs.inverseBaseMap x) →
      (((compatibleFunctor ⋙ CompatibleAtlasPresentation.saturationFunctor).map f) :
        StrongHom X'.presentation.saturatedPresentation
          B.presentation.saturatedPresentation).IsEtaleAtAllPieces y from hs _ heq
  rintro y rfl
  exact h

/-- Source descent of étaleness to an actual numerator. Let `φ` be a right
fraction from `A` to `B`, and let étale localized arrows `q i` to `A` have images
covering `A`, with each `q i ≫ φ` étale. Then the numerator of `φ` is strongly
étale. -/
theorem strongEtale_numerator_of_etale_source_cover
    (hSheaf : EtaleHomSheafStatement.{u, v})
    {A B : SaturatedAtlasPresentation.{u, v, v} K}
    (φ : (quasiIsomorphisms (K := K)).RightFraction A B)
    {ι : Type*} {U : ι → LocalizedCategory.{u, v, v} (K := K)}
    (q : ∀ i, U i ⟶ localizationFunctor.obj A) (hq : ∀ i, etale (q i))
    (hcover : ∀ x : localizedSpaceFunctor.obj (localizationFunctor.obj A),
      ∃ i, x ∈ Set.range (localizedSpaceFunctor.map (q i)))
    (hqF : ∀ i, etale (q i ≫ localizedRightFraction φ)) : strongEtale φ.f := by
  let e := localizedQuasiIso φ.s φ.hs
  intro x
  obtain ⟨i, u, hu⟩ := hcover (φ.s.baseMap x)
  have hg : etale (q i ≫ e.inv) := etale_comp (hq i) (etale_of_isIso e.inv)
  have hgf : etale ((q i ≫ e.inv) ≫ localizationFunctor.map φ.f) := by
    rw [Category.assoc]
    exact hqF i
  have hux : localizedSpaceFunctor.map (q i ≫ e.inv) u = x := by
    rw [Functor.map_comp]
    change localizedSpaceFunctor.map e.inv (localizedSpaceFunctor.map (q i) u) = x
    rw [hu]
    have he := ConcreteCategory.congr_hom
      (localizedSpaceFunctor_map_quasiIso_inv φ.s φ.hs) (φ.s.baseMap x)
    exact he.trans (φ.hs.1.homeomorph.symm_apply_apply x)
  have h := isEtaleAtAllPieces_of_localized_etale_comp hSheaf (q i ≫ e.inv) φ.f hg hgf u
  rwa [hux] at h

/-- Source descent of étaleness in the localized category follows from the
étale sheaf property for morphisms. -/
theorem localizedEtaleSourceDescent_of_etaleHomSheaf
    (hSheaf : EtaleHomSheafStatement.{u, v}) :
    LocalizedEtaleSourceDescentStatement.{u, v, w} := by
  intro K _ _ _ X Y F ι U q hq hcover hqF
  obtain ⟨A, rfl⟩ := localizedObjectEquiv.surjective X
  obtain ⟨B, rfl⟩ := localizedObjectEquiv.surjective Y
  obtain ⟨φ, rfl⟩ := exists_localizedRightFraction F
  rw [← localizedFractionEtale_eq_etale]
  exact (localizedFractionEtale_iff (localizedRightFraction φ)).mpr
    ⟨φ, rfl, strongEtale_numerator_of_etale_source_cover hSheaf φ q hq hcover hqF⟩

end SaturatedAtlasPresentation

end Langlands.Analytic
