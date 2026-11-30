import Langlands.Geometry.Analytic.CoefficientActionContinuityStatement
import Langlands.Geometry.Analytic.GroundFieldExtensionCoefficientChartRestriction
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeNormalization
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeTest
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeRestriction
import Langlands.Geometry.Analytic.SemilinearAnalyticDomainRestriction

/-! # Proof: continuity of coefficient actions on analytic scalar extensions

The theorem `coefficientActionContinuityStatement` proves
`CoefficientActionContinuityStatement`: a topological group acting on `L` through
isometric automorphisms over `K` with continuous orbits acts on the scalar extension
of an analytic space over `K` in a way that passes the continuity tests
`IsContinuousSemilinearAction`.

Every affinoid probe of the scalar extension is isomorphic, over the ambient space,
to the probe of a saturated chart (`exists_iso_saturatedChartProbe`), so it suffices
to test the chart domains of the scalar-extended atlas. On such a chart domain the
coefficient lift restricts to a compatible map
(`coefficientChartDomainRestriction`), and its greatest-chart pullback is the
bounded section operator `openDomainSectionMap` on a common open subgroup, whose
spectral displacement is small near the identity
(`eventually_spectral_displacement_le`).

The Hausdorff hypothesis of the statement is not used.
-/

noncomputable section

universe u v z

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Analytic.SpaceOverField

open _root_.CategoryTheory Filter Set CompleteUltrametricField
open scoped Topology
open CompatibleAtlasPresentation (localizationFunctor saturationFunctor localizedSaturationFunctor)
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField
open SemilinearAffinoidProbe

variable {K L : CompleteUltrametricField.{u}}

private abbrev Q (F : CompleteUltrametricField.{u}) :
    F.CompatibleCategory.{u, v} ⥤ F.CompatibleAnalyticCategory.{u, v} :=
  localizationFunctor

/-- A commuting square in a fixed analytic fibre gives a commuting square of
field-changing arrows with the same field map. -/
theorem homMk_fixedFieldAnalyticInclusion_square {M : CompleteUltrametricField.{u}} (d : M ⟶ M)
    {X Y : M.CompatibleAnalyticCategory.{u, v}} (i : X ⟶ Y)
    (r : X ⟶ (localizedExtend d).obj X) (m : Y ⟶ (localizedExtend d).obj Y)
    (h : r ≫ (localizedExtend d).map i = i ≫ m) :
    homMk (Y := withField M X) (X := withField M X) d r ≫ (fixedFieldAnalyticInclusion M).map i =
      (fixedFieldAnalyticInclusion M).map i ≫ homMk (Y := withField M Y) (X := withField M Y) d m := by
  rw [homMk_comp_fixedField, fixedField_comp_homMk, h]

namespace SemilinearAffinoidProbe

open PresentedAffinoidAlgebra.GroundFieldExtension (iota)

variable {M : CompleteUltrametricField.{u}} {Z : M.CompatibleAnalyticCategory.{u, v}}
  (U : SemilinearAffinoidProbe (withField M Z))

/-- The field-changing endomorphism of a probe whose analytic component is the
localization of a compatible map into the scalar extension of its atlas. -/
abbrev fibreRestrictionHom (d : M ⟶ M) (r : U.atlas ⟶ (compatibleExtend d).obj U.atlas) :
    withField M ((Q M).obj U.atlas) ⟶ withField M ((Q M).obj U.atlas) :=
  homMk (Y := withField M ((Q M).obj U.atlas)) (X := withField M ((Q M).obj U.atlas)) d
    ((Q M).map r)

/-- If the localization of a compatible map `r` of the atlas commutes with the
probe inclusion and a map `m` of the ambient fibre, then the field-changing
endomorphism built from `r` commutes with the probe arrow and the one built
from `m`. -/
theorem fibreRestrictionHom_comp_arrow (d : M ⟶ M)
    (r : U.atlas ⟶ (compatibleExtend d).obj U.atlas) (m : Z ⟶ (localizedExtend d).obj Z)
    (hr : (Q M).map r ≫ (localizedExtend d).map U.inclusion = U.inclusion ≫ m) :
    U.fibreRestrictionHom d r ≫ U.arrow =
      U.arrow ≫ homMk (Y := withField M Z) (X := withField M Z) d m :=
  homMk_fixedFieldAnalyticInclusion_square d U.inclusion ((Q M).map r) m hr

/-- The strong representative of `fibreRestrictionHom d r` is `r` itself. -/
theorem strongRepresentative_fibreRestrictionHom (d : M ⟶ M)
    (r : U.atlas ⟶ (compatibleExtend d).obj U.atlas) :
    U.strongRepresentative (U.fibreRestrictionHom d r) = r := by
  change (greatestTargetHomEquiv (A := U.atlas) (B := U.extendedAtlas d) U.chart
    (U.extended_contains d)).symm ((Q M).map r) = r
  rw [← greatestTargetHomEquiv_apply (B := U.extendedAtlas d) U.chart (U.extended_contains d) r,
    Equiv.symm_apply_apply]

/-- The bounded pullback of `fibreRestrictionHom d r` is the greatest-chart
pullback of `r` after the scalar embedding. -/
theorem boundedPullback_fibreRestrictionHom (d : M ⟶ M)
    (r : U.atlas ⟶ (compatibleExtend d).obj U.atlas) :
    U.boundedPullback (U.fibreRestrictionHom d r) =
      letI := d.normedAlgebra
      (r.toStrongHom.pullbackAtTop U.chart (U.extended_contains d) U.chart).toBoundedRingHom.comp
        (iota M M U.algebra).toBoundedRingHom :=
  congrArg (fun f : U.atlas ⟶ U.extendedAtlas d =>
      letI := d.normedAlgebra
      (f.toStrongHom.pullbackAtTop U.chart (U.extended_contains d) U.chart).toBoundedRingHom.comp
        (iota M M U.algebra).toBoundedRingHom)
    (U.strongRepresentative_fibreRestrictionHom d r)

/-- If an automorphism and its inverse have field-changing restrictions to a
probe coming from compatible maps of its atlas, then the near-identity test
reduces to a bound for the greatest-chart pullback of the restriction. -/
theorem isNearIdentity_of_fibreRestriction (σ : Aut (withField M Z)) (d d' : M ⟶ M)
    (m : Z ⟶ (localizedExtend d).obj Z) (m' : Z ⟶ (localizedExtend d').obj Z)
    (hσ : σ.asIso.hom = homMk (Y := withField M Z) (X := withField M Z) d m)
    (hσ' : σ.asIso.inv = homMk (Y := withField M Z) (X := withField M Z) d' m')
    (r : U.atlas ⟶ (compatibleExtend d).obj U.atlas)
    (r' : U.atlas ⟶ (compatibleExtend d').obj U.atlas)
    (hr : (Q M).map r ≫ (localizedExtend d).map U.inclusion = U.inclusion ≫ m)
    (hr' : (Q M).map r' ≫ (localizedExtend d').map U.inclusion = U.inclusion ≫ m')
    {s : U.algebra} {ε : ℝ}
    (hb : ∀ x : BanachSpectrum U.algebra,
      x (U.boundedPullback (U.fibreRestrictionHom d r) s - s) ≤ ε) :
    U.IsNearIdentity σ s ε := by
  have := U.mono_arrow
  have h₁ : U.fibreRestrictionHom d r ≫ U.arrow = U.arrow ≫ σ.asIso.hom :=
    (U.fibreRestrictionHom_comp_arrow d r m hr).trans (congrArg (U.arrow ≫ ·) hσ.symm)
  have h₂ : U.fibreRestrictionHom d' r' ≫ U.arrow = U.arrow ≫ σ.asIso.inv :=
    (U.fibreRestrictionHom_comp_arrow d' r' m' hr').trans (congrArg (U.arrow ≫ ·) hσ'.symm)
  let a : Aut (withField M ((Q M).obj U.atlas)) := Aut.of
    { hom := U.fibreRestrictionHom d r
      inv := U.fibreRestrictionHom d' r'
      hom_inv_id := by
        apply (cancel_mono U.arrow).mp
        rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono U.arrow).mp
        rw [Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp] }
  exact U.isNearIdentity_of_boundedPullback a h₁ hb

end SemilinearAffinoidProbe

namespace CoefficientActionContinuity

variable (e : K ⟶ L) (A : K.CompatibleCategory.{u, v})

section SaturatedIndex

variable (S : (saturationFunctor.obj ((compatibleExtend e).obj A)).presentation.atlas.Index)

/-- The chart-domain inclusion of the scalar extension is the strong inclusion
of the corresponding saturated chart. Both are maps out of a presentation with a
greatest chart and have the same pullback to that chart. -/
theorem scalarExtendedChartDomainInclusion_eq_strongInclusion :
    scalarExtendedChartDomainInclusion e A S =
      saturatedChartStrongInclusion ((compatibleExtend e).obj A) S := by
  let B := (compatibleExtend e).obj A
  let P := scalarExtendedChartDomainTop e A S
  let H : P.presentation.atlas.HasAllLocalDomains :=
    ((SaturatedAtlasPresentation.ofSaturation B.presentation).domain
      ((SaturatedAtlasPresentation.ofSaturation B.presentation).chartDomain S)).hasAllLocalDomains
  let j := (B.presentation.atlas.saturatedRepresentative S).index
  have hI := B.presentation.saturatedChartDomainInclusion_admissible S
  have hJ := saturatedChartStrongInclusion_parent_admissible B S
  have pI := B.presentation.saturatedChartDomainInclusion_pullback S hI
  have pJ := saturatedChartStrongInclusion_pullback_parent B S
  exact (AffinoidAtlasPresentation.CompatibleStrongHom.fromChartPullback_eq P H j
      (scalarExtendedChartDomainInclusion e A S) hI).symm.trans
    ((congrArg (AffinoidAtlasPresentation.CompatibleStrongHom.fromChartPullback P H j)
      (pI.trans pJ.symm)).trans
      (AffinoidAtlasPresentation.CompatibleStrongHom.fromChartPullback_eq P H j
        (saturatedChartStrongInclusion B S) hJ))

/-- After localization, the chart-domain inclusion of the scalar extension is
the inclusion of the saturated chart probe. -/
theorem localizationFunctor_map_scalarExtendedChartDomainInclusion :
    (Q L).map (scalarExtendedChartDomainInclusion e A S) =
      (saturatedChartProbe ((compatibleExtend e).obj A) S).inclusion := by
  rw [scalarExtendedChartDomainInclusion_eq_strongInclusion]
  exact localizationFunctor_map_saturatedChartStrongInclusion _ S

end SaturatedIndex

variable (S : letI := e.normedAlgebra;
  (IndexedAffinoidAtlas.GroundFieldExtension.atlas K L A.presentation.atlas).localDomainFamily)

/-- A chosen chart domain index, read as an index of the saturated atlas. -/
abbrev saturatedIndex :
    (saturationFunctor.obj ((compatibleExtend e).obj A)).presentation.atlas.Index :=
  S

local notation "V" => saturatedChartProbe (Functor.obj (compatibleExtend e) A) (saturatedIndex e A S)

/-- The chart-domain inclusion of a scalar extension is an affinoid domain
embedding after saturation. -/
theorem chartDomain_isAffinoidDomain :
    SaturatedAtlasPresentation.IsAffinoidDomainEmbedding (localizedSaturationFunctor.map
      ((Q L).map (scalarExtendedChartDomainInclusion e A S))) := by
  have h := (V).isAffinoidDomain
  rw [← localizationFunctor_map_scalarExtendedChartDomainInclusion e A (saturatedIndex e A S)] at h
  exact h

/-- The chosen chart domain of the scalar extension, as a fixed-field probe of the
scalar extension. Its atlas is the chart-domain atlas and its chart is the
greatest chart of that atlas. -/
abbrev chartDomainProbe :
    SemilinearAffinoidProbe (withField L ((Q L).obj ((compatibleExtend e).obj A))) where
  atlas := scalarExtendedChartDomain e A S
  chart := (scalarExtendedChartDomainTop e A S).topChart
  contains := (scalarExtendedChartDomainTop e A S).top_contains
  inclusion := (Q L).map (scalarExtendedChartDomainInclusion e A S)
  isAffinoidDomain := chartDomain_isAffinoidDomain e A S

local notation "W" => chartDomainProbe e A S

/-- The chart-domain probe and the saturated chart probe of the same index have
the same arrow into the scalar extension. -/
theorem chartDomainProbe_arrow : (W).arrow = (V).arrow := by
  change (fixedFieldAnalyticInclusion L).map _ = (fixedFieldAnalyticInclusion L).map _
  exact congrArg (fixedFieldAnalyticInclusion L).map
    (localizationFunctor_map_scalarExtendedChartDomainInclusion e A (saturatedIndex e A S))

section Restriction

variable (c : letI := e.normedAlgebra; (scalarExtendedChartRepresentative e A S).domain.FiniteRationalCover)
  (τ : CoefficientAutomorphisms e) (hτ : τ⁻¹ ∈ scalarExtendedChartCoverSectionSubgroup e A S c)

/-- The restricted coefficient lift commutes with the inclusion of the
chart-domain probe and the coefficient lift of the scalar extension. -/
theorem chartDomainProbe_square :
    (Q L).map (coefficientChartDomainRestriction e A S c τ hτ) ≫
        (localizedExtend (coefficientFieldMap τ⁻¹)).map (W).inclusion =
      (W).inclusion ≫ coefficientLiftMap e ((Q K).obj A) τ :=
  coefficientChartDomainRestriction_comp_inclusion e A S c τ hτ

set_option maxHeartbeats 1000000 in
/-- On the chart-domain probe, the near-identity test for a coefficient
automorphism reduces to the bound for the restricted section pullback. -/
theorem chartDomainProbe_isNearIdentity (s : scalarExtendedChartDomainAlgebra e A S) {ε : ℝ}
    (hb : ∀ x : BanachSpectrum (scalarExtendedChartDomainAlgebra e A S),
      x (coefficientChartDomainSectionPullback e A S c τ hτ s - s) ≤ ε) :
    (W).IsNearIdentity (coefficientAnalyticAction e ((Q K).obj A) τ) s ε := by
  have hτ' : τ⁻¹⁻¹ ∈ scalarExtendedChartCoverSectionSubgroup e A S c := Subgroup.inv_mem _ hτ
  refine (W).isNearIdentity_of_fibreRestriction (coefficientAnalyticAction e ((Q K).obj A) τ)
    (coefficientFieldMap τ⁻¹) (coefficientFieldMap τ⁻¹⁻¹)
    (coefficientLiftMap e ((Q K).obj A) τ) (coefficientLiftMap e ((Q K).obj A) τ⁻¹)
    (coefficientLift_eq_homMk e ((Q K).obj A) τ) (coefficientLift_eq_homMk e ((Q K).obj A) τ⁻¹)
    (coefficientChartDomainRestriction e A S c τ hτ)
    (coefficientChartDomainRestriction e A S c τ⁻¹ hτ')
    (chartDomainProbe_square e A S c τ hτ)
    (chartDomainProbe_square e A S c τ⁻¹ hτ') ?_
  rw [SemilinearAffinoidProbe.boundedPullback_fibreRestrictionHom]
  exact hb

end Restriction

section Eventually

variable {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (φ : G →* CoefficientAutomorphisms e)
  (hφ : ∀ t : L, Continuous (fun g : G => (φ g).val t))

include hφ in
set_option maxHeartbeats 1000000 in
/-- Near the identity of a topological group acting through coefficient
automorphisms with continuous orbit maps, the near-identity test holds on the
chart-domain probe for a given section and tolerance. -/
theorem chartDomainProbe_eventually_isNearIdentity (s : scalarExtendedChartDomainAlgebra e A S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : G),
      (W).IsNearIdentity (coefficientAnalyticAction e ((Q K).obj A) (φ g)) s ε := by
  let := e.normedAlgebra
  let c : (scalarExtendedChartRepresentative e A S).domain.FiniteRationalCover :=
    PresentedAffinoidAlgebra.Domain.finiteRationalCoverData _
  let J := scalarExtendedChartCoverSectionOpenSubgroup e A S c φ hφ
  have h1 := PresentedAffinoidAlgebra.GroundFieldExtension.eventually_spectral_displacement_le K L
    (A.presentation.atlas.algebra (scalarExtendedChartRepresentative e A S).index) c φ hφ s hε
  have hmap : Filter.map (fun h : J => (h : G)) (𝓝 (1 : J)) = 𝓝 (1 : G) :=
    J.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : J)
  have h2 : ∀ᶠ k in 𝓝 (1 : G), ∃ hk : k ∈ J, ∀ x : BanachSpectrum
      (scalarExtendedChartDomainAlgebra e A S),
      x (coefficientChartDomainSectionPullback e A S c (φ k)⁻¹
        (by simpa only [inv_inv] using
          (mem_scalarExtendedChartCoverSectionOpenSubgroup e A S c φ hφ k).mp hk) s - s) ≤ ε := by
    rw [← hmap, Filter.eventually_map]
    filter_upwards [h1] with h hh
    refine ⟨h.property, ?_⟩
    rw [coefficientChartDomainSectionPullback_eq_openDomainSectionMap e A S c φ hφ h]
    exact hh
  have h3 := (continuous_inv.tendsto' (1 : G) 1 inv_one).eventually h2
  filter_upwards [h3] with g ⟨hk, hb⟩
  have hg : φ g = (φ g⁻¹)⁻¹ := by rw [map_inv, inv_inv]
  rw [hg]
  exact chartDomainProbe_isNearIdentity e A S c (φ g⁻¹)⁻¹ _ s hb

end Eventually

end CoefficientActionContinuity

open CoefficientActionContinuity in
/-- Continuity of coefficient actions on analytic scalar extensions: a topological
group acting on `L` through isometric automorphisms over `K` with continuous orbit
maps acts continuously, in the sense of `IsContinuousSemilinearAction`, on the
scalar extension to `L` of every analytic space over `K`. -/
theorem coefficientActionContinuityStatement : CoefficientActionContinuityStatement.{u, v, z} := by
  intro K L e X G _ _ _ φ _ hφ
  have hφ' : ∀ t : L, Continuous (fun g : G => (φ g).val t) := hφ
  obtain ⟨A, rfl⟩ := CompatibleAtlasPresentation.localizedObjectEquiv.surjective X
  intro U s ε hε
  obtain ⟨i, b, hb⟩ := exists_iso_saturatedChartProbe ((compatibleExtend e).obj A) U
  let i' : letI := e.normedAlgebra;
      (IndexedAffinoidAtlas.GroundFieldExtension.atlas K L A.presentation.atlas).localDomainFamily :=
    i
  let f : U.topPresentation.overField ≅ (chartDomainProbe e A i').topPresentation.overField :=
    (fixedFieldAnalyticInclusion L).mapIso b
  have hf : f.hom ≫ (chartDomainProbe e A i').arrow ≫ 𝟙 _ = U.arrow := by
    rw [Category.comp_id, chartDomainProbe_arrow e A i']
    exact hb
  let t := (chartDomainProbe e A i').topPresentation.fieldChangingPullback U.topPresentation f.inv s
  filter_upwards [chartDomainProbe_eventually_isNearIdentity e A i' φ hφ' t hε] with g hg
  exact U.isNearIdentity_of_intertwiningIso (chartDomainProbe e A i') f (𝟙 _) hf _ _
    ((Category.id_comp _).trans (Category.comp_id _).symm) s hg

end Langlands.Analytic.SpaceOverField
