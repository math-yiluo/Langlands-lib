import Langlands.Geometry.Analytic.ChartDomainSpectralTests
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeTest
import Langlands.Geometry.Analytic.SemilinearAnalyticDomainRestriction
import Langlands.Geometry.Analytic.SemilinearCompactNeighborhoods
import Langlands.Geometry.Analytic.StrongDomainEmbeddingComposition

/-! # The continuous action on a compact analytic domain -/

noncomputable section

open CategoryTheory Filter Set
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u v z

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField
open CompatibleAtlasPresentation
  (localizationFunctor localizedSaturationFunctor saturationFunctor)
open AffinoidAtlasPresentation.StrongHom (IsDomainEmbedding)
open SaturatedAtlasPresentation (IsAnalyticDomainEmbedding IsAffinoidDomainEmbedding
  chartDomainFullChart range_chart_subset_chartDomainFullChart)

variable {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})

local notation "Q" => localizationFunctor (K := K.carrier)
local notation "R" => localizedSaturationFunctor (K := K.carrier)

private abbrev ambientSaturation : SaturatedAtlasPresentation.{u, max u v, max u v} K :=
  saturationFunctor.obj A

private abbrev ambientObject : SpaceOverField.{u, v} := withField K ((Q).obj A)

local notation "S" => ambientSaturation A

variable (D : (ambientSaturation A).AnalyticDomain)

/-- The compatible presentation of the actual domain. -/
abbrev semilinearDomainAtlas : K.CompatibleCategory.{u, v} :=
  SaturatedAtlasPresentation.compatibleFunctor.obj ((S).domain D)

private def strongDomainInclusion :
    saturationFunctor.obj (semilinearDomainAtlas A D) ⟶ (S) :=
  ((S).domain D).saturationIso.hom ≫ (S).domainInclusion D

private theorem strongDomainInclusion_isDomainEmbedding :
    IsDomainEmbedding (strongDomainInclusion A D) := by
  let T := (S).domain D
  have h := SaturatedAtlasPresentation.isQuasiIso_of_isIso T.saturationIso.hom
  exact IsDomainEmbedding.saturatedComp ⟨h.1.isEmbedding, h.2⟩
    ((S).domainInclusion_isDomainEmbedding D)
    (saturationFunctor.obj (semilinearDomainAtlas A D)).hasAllLocalDomains T.hasAllLocalDomains

/-- The canonical inclusion in the fixed-field localization. -/
def semilinearDomainInclusion : (Q).obj (semilinearDomainAtlas A D) ⟶ (Q).obj A :=
  (R).preimage (SaturatedAtlasPresentation.localizationFunctor.map (strongDomainInclusion A D))

theorem map_semilinearDomainInclusion :
    (R).map (semilinearDomainInclusion A D) =
      SaturatedAtlasPresentation.localizationFunctor.map (strongDomainInclusion A D) :=
  Functor.map_preimage _ _

theorem semilinearDomainInclusion_isAnalyticDomainEmbedding :
    IsAnalyticDomainEmbedding ((R).map (semilinearDomainInclusion A D)) := by
  rw [map_semilinearDomainInclusion]
  exact SaturatedAtlasPresentation.isAnalyticDomainEmbedding_localizationFunctor_map_of_isDomainEmbedding
    (strongDomainInclusion A D) (strongDomainInclusion_isDomainEmbedding A D)

/-- The canonical domain inclusion in the varying-field analytic category. -/
abbrev semilinearDomainArrow :
    withField K ((Q).obj (semilinearDomainAtlas A D)) ⟶ withField K ((Q).obj A) :=
  (fixedFieldAnalyticInclusion K).map (semilinearDomainInclusion A D)

theorem range_semilinearDomainArrow :
    range (underlyingMap (semilinearDomainArrow A D)) = D.carrier := by
  let F := SaturatedAtlasPresentation.localizedSpaceFunctor (K := K.carrier)
  let j := semilinearDomainInclusion A D
  have h := Functor.congr_hom CompatibleAtlasPresentation.localizedSaturationFunctor_spaceFunctor j
  change F.map ((R).map j) = K.underlyingSpace.map j at h
  change range (underlyingSpaceFunctor.map ((fixedFieldAnalyticInclusion K).map j)) = _
  rw [underlyingSpaceFunctor_map_fixedFieldAnalyticInclusion, ← h, map_semilinearDomainInclusion,
    SaturatedAtlasPresentation.localizedSpaceFunctor_map]
  change range (Subtype.val : D → (S).presentation.space) = D.carrier
  exact Subtype.range_coe

private theorem probeInAmbient_isAffinoidDomain
    (U : SemilinearAffinoidProbe (withField K ((Q).obj (semilinearDomainAtlas A D)))) :
    IsAffinoidDomainEmbedding ((R).map (U.inclusion ≫ semilinearDomainInclusion A D)) := by
  let T := saturationFunctor.obj (semilinearDomainAtlas A D)
  obtain ⟨i, e, hU⟩ := U.isAffinoidDomain
  change T.presentation.atlas.Index at i
  let f := T.domainInclusion (T.chartDomain i)
  let g := strongDomainInclusion A D
  have hfg : IsDomainEmbedding (f ≫ g) :=
    (T.domainInclusion_isDomainEmbedding (T.chartDomain i)).saturatedComp
      (strongDomainInclusion_isDomainEmbedding A D) (T.domain (T.chartDomain i)).hasAllLocalDomains
      T.hasAllLocalDomains
  have h := SaturatedAtlasPresentation.isAffinoidDomainEmbedding_map_of_greatestChart
    (f ≫ g) hfg (chartDomainFullChart T i) (range_chart_subset_chartDomainFullChart T i)
  change (R).map U.inclusion = e.hom ≫ SaturatedAtlasPresentation.localizationFunctor.map f at hU
  rw [Functor.map_comp, map_semilinearDomainInclusion, hU, Category.assoc, ← Functor.map_comp]
  exact h.iso_comp e

private def probeInAmbient
    (U : SemilinearAffinoidProbe (withField K ((Q).obj (semilinearDomainAtlas A D)))) :
    SemilinearAffinoidProbe (withField K ((Q).obj A)) :=
  ⟨U.atlas, U.chart, U.contains, U.inclusion ≫ semilinearDomainInclusion A D,
    probeInAmbient_isAffinoidDomain A D U⟩

private theorem probeInAmbient_arrow
    (U : SemilinearAffinoidProbe (withField K ((Q).obj (semilinearDomainAtlas A D)))) :
    (probeInAmbient A D U).arrow = U.arrow ≫ semilinearDomainArrow A D :=
  (fixedFieldAnalyticInclusion K).map_comp _ _

variable {G : Type z} [Group G]
  (ρ : G →* Aut (ambientObject A))
  (hInv : ∀ g, underlyingMap (ρ g).asIso.hom '' D.carrier = D.carrier)

/-- A group preserving the domain acts on its actual analytic object. -/
def semilinearDomainAction : G →* Aut (withField K ((Q).obj (semilinearDomainAtlas A D))) :=
  invariantAnalyticDomainAction (semilinearDomainInclusion_isAnalyticDomainEmbedding A D)
    ρ fun g => by
      change underlyingMap (ρ g).asIso.hom '' range (underlyingMap (semilinearDomainArrow A D)) =
        range (underlyingMap (semilinearDomainArrow A D))
      rw [range_semilinearDomainArrow]
      exact hInv g

theorem semilinearDomainAction_comm (g : G) :
    (semilinearDomainAction A D ρ hInv g).asIso.hom ≫ semilinearDomainArrow A D =
      semilinearDomainArrow A D ≫ (ρ g).asIso.hom :=
  invariantAnalyticDomainAction_comm _ _ _ g

variable [TopologicalSpace G]

/-- Restriction to an invariant analytic domain preserves the full
semilinear affinoid tests. -/
theorem isContinuousSemilinearAction_semilinearDomainAction
    (hρ : IsContinuousSemilinearAction ρ) :
    IsContinuousSemilinearAction (semilinearDomainAction A D ρ hInv) := by
  intro U s ε hε
  let V := probeInAmbient A D U
  filter_upwards [hρ V s ε hε] with g hg
  obtain ⟨a, ha, hb⟩ := V.boundedPullback_of_isNearIdentity hg
  apply U.isNearIdentity_of_boundedPullback a ?_ hb
  let j := semilinearDomainArrow A D
  have : Mono j :=
    mono_fixedField_analyticDomainEmbedding (semilinearDomainInclusion_isAnalyticDomainEmbedding A D)
  have hV : V.arrow = U.arrow ≫ j := probeInAmbient_arrow A D U
  apply (cancel_mono j).mp
  rw [Category.assoc, ← hV, ha, Category.assoc, semilinearDomainAction_comm A D ρ hInv g]
  exact (congrArg (fun p => p ≫ (ρ g).asIso.hom) hV).trans (Category.assoc _ _ _)

/-- Affinoid continuity pulls back along a continuous homomorphism of
operator groups. -/
theorem IsContinuousSemilinearAction.comp {X : SpaceOverField.{u, v}}
    {H : Type*} [Group H] [TopologicalSpace H] {σ : G →* Aut X}
    (hσ : IsContinuousSemilinearAction σ) (ν : H →ₜ* G) :
    IsContinuousSemilinearAction (σ.comp ν.toMonoidHom) := by
  intro U s ε hε
  have h := hσ U s ε hε
  rw [← ν.map_one] at h
  exact ν.continuous.continuousAt.eventually h

variable [IsTopologicalGroup G] (hρ : IsContinuousSemilinearAction ρ) (hD : IsCompact D.carrier)

private abbrev domainOperators : OpenSubgroup G := compactDomainOpenStabilizer A ρ hρ D hD

/-- The setwise stabilizer of the compact domain acts on its analytic
domain object by the actual restrictions. -/
def compactDomainAction :
    domainOperators A D ρ hρ hD →* Aut (withField K ((Q).obj (semilinearDomainAtlas A D))) :=
  semilinearDomainAction A D (ρ.comp (domainOperators A D ρ hρ hD).toSubgroup.subtype)
    (fun g => (mem_compactDomainOpenStabilizer A ρ hρ D hD g.1).mp g.2)

theorem compactDomainAction_comm (g : domainOperators A D ρ hρ hD) :
    (compactDomainAction A D ρ hρ hD g).asIso.hom ≫ semilinearDomainArrow A D =
      semilinearDomainArrow A D ≫ (ρ g.1).asIso.hom :=
  semilinearDomainAction_comm A D _ _ g

/-- The actual stabilizer action on a compact domain is continuous in
the full semilinear affinoid tests. -/
theorem isContinuousSemilinearAction_compactDomainAction :
    IsContinuousSemilinearAction (compactDomainAction A D ρ hρ hD) :=
  isContinuousSemilinearAction_semilinearDomainAction A D _ _
    (hρ.comp ⟨(domainOperators A D ρ hρ hD).toSubgroup.subtype, continuous_subtype_val⟩)

end Langlands.Analytic.SpaceOverField
