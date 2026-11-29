import Langlands.Geometry.Analytic.GroundFieldExtensionSemilinearDomainPullback
import Langlands.Geometry.Analytic.OriginalChartSourceMaps
import Langlands.Geometry.Analytic.SaturatedChartDomainInclusion

/-! # Restricting the scalar-extension tower comparison to chart domains -/

noncomputable section

universe u v w

namespace Langlands.Analytic.IndexedAffinoidAtlas.GroundFieldExtension

open Set AffinoidAtlasPresentation PresentedAffinoidAlgebra SaturatedAtlasPresentation

variable (K L M : Type u)
  [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  [NormedField M] [IsUltrametricDist M] [CompleteSpace M]
  [NormedAlgebra L M] [NormedAlgebra K M] [IsScalarTower K L M]
  {X : Type v} [TopologicalSpace X] (a : IndexedAffinoidAtlas.{u, v, max u w} K X)

local notation "B" => presentation K L a
local notation "D" => presentation K M a
local notation "E" => presentation L M (atlas K L a)

variable (S : (atlas K L a).localDomainFamily) (T : (atlas K M a).localDomainFamily)

local notation "P" => saturatedChartDomain B S
local notation "Q" => saturatedChartDomain D T
local notation "U" => saturatedRepresentative (AffinoidAtlasPresentation.atlas B) S
local notation "V" => saturatedRepresentative (AffinoidAtlasPresentation.atlas D) T
local notation "W" => extendedLocalDomain K L M a
  (LocalDomain.index (a := atlas K L a) U) (LocalDomain.domain (a := atlas K L a) U)
local notation "F" => towerCompatibleHom K L M a

include S in
omit [NormedAlgebra K M] [IsScalarTower K L M] in
/-- The successive extension of a chart domain retains its greatest chart,
since scalar extension retains chart inclusions. -/
def extendedChartDomainTop : TopChartPresentation.{u, max u w, max u w} M where
  presentation := presentation L M (P).presentation.atlas
  topChart := (P).topChart
  top_contains j :=
    (range_chart_subset_iff L M (P).presentation.atlas j (P).topChart).2 ((P).top_contains j)

local notation "R" => extendedChartDomainTop K L M a S

include T in
private theorem chartDomain_hasAllLocalDomains : (Q).presentation.atlas.HasAllLocalDomains :=
  ((ofSaturation (D)).domain ((ofSaturation (D)).chartDomain T)).hasAllLocalDomains

include S T

variable (h : (towerCompatibleHom K L M a).baseMap ''
    (saturatedRepresentative (atlas K M a) T).locus ⊆
    (extendedLocalDomain K L M a (saturatedRepresentative (atlas K L a) S).index
      (saturatedRepresentative (atlas K L a) S).domain).locus)

include h

local notation "φ" => StrongHom.localDomainPullback (CompatibleStrongHom.toStrongHom F) V W h

/-- The bounded tower pullback between the full domain algebras determines a
compatible strong map to the successive extension of the target domain. -/
def towerChartDomainRestriction : CompatibleStrongHom (Q).presentation (R).presentation :=
  CompatibleStrongHom.fromChartPullback (Q) (chartDomain_hasAllLocalDomains K M a T)
    (R).topChart φ

local notation "r" => towerChartDomainRestriction K L M a S T h

theorem towerChartDomainRestriction_admissible :
    (r).baseMap '' range ((Q).presentation.atlas.chart (Q).topChart) ⊆
      range ((R).presentation.atlas.chart (R).topChart) :=
  CompatibleStrongHom.fromChartPullback_admissible (Q) (chartDomain_hasAllLocalDomains K M a T)
    (R).topChart φ (Q).topChart

/-- The actual restricted map retains the complete bounded pullback at the
greatest charts. -/
theorem towerChartDomainRestriction_pullback
    (hr : (r).baseMap '' range ((Q).presentation.atlas.chart (Q).topChart) ⊆
      range ((R).presentation.atlas.chart (R).topChart)) :
    (r).pullback (Q).topChart (R).topChart hr = φ :=
  CompatibleStrongHom.fromChartPullback_pullback_top (Q)
    (chartDomain_hasAllLocalDomains K M a T) (R).topChart φ hr

/-- The section pullback from the original target domain uses the scalar
embedding followed by the bounded greatest-chart pullback. -/
def towerChartDomainSectionPullback : BoundedRingHom (U).algebra (V).algebra :=
  let p := (r).pullback (Q).topChart (R).topChart
    (towerChartDomainRestriction_admissible K L M a S T h)
  p.toBoundedRingHom.comp
    (PresentedAffinoidAlgebra.GroundFieldExtension.iota L M (U).algebra).toBoundedRingHom

theorem towerChartDomainSectionPullback_eq :
    towerChartDomainSectionPullback K L M a S T h =
      (φ).toBoundedRingHom.comp
        (PresentedAffinoidAlgebra.GroundFieldExtension.iota L M (U).algebra).toBoundedRingHom :=
  congrArg (fun p : BoundedAlgHom M (W).algebra (V).algebra => p.toBoundedRingHom.comp
    (PresentedAffinoidAlgebra.GroundFieldExtension.iota L M (U).algebra).toBoundedRingHom)
    (towerChartDomainRestriction_pullback K L M a S T h
      (towerChartDomainRestriction_admissible K L M a S T h))

set_option maxHeartbeats 400000 in
/-- If the original source parent chart is contained in the target parent,
the restriction square commutes as an equality of compatible strong maps. -/
theorem towerChartDomainRestriction_comp_inclusion
    (hp : range (a.chart (V).index) ⊆ range (a.chart (U).index)) :
    (r).comp (AffinoidAtlasPresentation.GroundFieldExtension.compatibleMap L M
      ((B).saturatedChartDomainInclusion S)) =
      ((D).saturatedChartDomainInclusion T).comp (F) := by
  let I := (D).saturatedChartDomainInclusion T
  let J := AffinoidAtlasPresentation.GroundFieldExtension.compatibleMap L M
    ((B).saturatedChartDomainInclusion S)
  have hI := (D).saturatedChartDomainInclusion_admissible T
  have hJ : J.baseMap '' range ((R).presentation.atlas.chart (R).topChart) ⊆
      range ((E).atlas.chart (U).index) :=
    (AffinoidAtlasPresentation.GroundFieldExtension.admissible_iff L M
      ((B).saturatedChartDomainInclusion S).toStrongHom
      ((B).saturatedChartDomainInclusion S).compatible (P).topChart (U).index).2
        ((B).saturatedChartDomainInclusion_admissible S)
  have hF : (F).baseMap '' range ((D).atlas.chart (V).index) ⊆ range ((E).atlas.chart (U).index) :=
    (towerAdmissible_iff K L M a (V).index (U).index).2
      ((range_chart_subset_iff L M (atlas K L a) (V).index (U).index).2
        ((range_chart_subset_iff K L a (V).index (U).index).2 hp))
  have hIF := I.toStrongHom.comp_admissible (F).toStrongHom
    (Q).topChart (V).index (U).index hI hF
  have pJ : J.pullback (R).topChart (U).index hJ = (W).domain.baseMap :=
    congrArg (PresentedAffinoidAlgebra.GroundFieldExtension.map L M)
      ((B).saturatedChartDomainInclusion_pullback S ((B).saturatedChartDomainInclusion_admissible S))
  have pI : I.pullback (Q).topChart (V).index hI = (V).domain.baseMap :=
    (D).saturatedChartDomainInclusion_pullback T hI
  let ψ : BoundedAlgHom M (W).algebra (V).algebra := φ
  let sourceParent : BoundedAlgHom M ((D).atlas.algebra (V).index) (V).algebra :=
    (V).domain.baseMap
  let targetParent : BoundedAlgHom M ((E).atlas.algebra (U).index) (W).algebra :=
    (W).domain.baseMap
  let towerParent : BoundedAlgHom M ((E).atlas.algebra (U).index) ((D).atlas.algebra (V).index) :=
    (F).pullback (V).index (U).index hF
  let hLocal := (F).toStrongHom.localDomain_parent_admissible (V) (W) h
  let localParent : BoundedAlgHom M ((E).atlas.algebra (U).index) (V).algebra :=
    (F).toStrongHom.localChartPullback (V) (W).index hLocal
  have pullback_target : ψ.comp (J.pullback (R).topChart (U).index hJ) =
      ψ.comp targetParent :=
    congrArg ψ.comp pJ
  have pullback_domain : ψ.comp targetParent = localParent :=
    (F).toStrongHom.localDomainPullback_comp_baseMap (V) (W) h
  have pullback_parent : localParent = sourceParent.comp towerParent :=
    (F).toStrongHom.localChartPullback_of_parent_admissible (F).coherent (V) (U).index hF hLocal
  have pullback_source : sourceParent.comp towerParent =
      (I.pullback (Q).topChart (V).index hI).comp towerParent :=
    congrArg (fun p : BoundedAlgHom M ((D).atlas.algebra (V).index) (V).algebra =>
      p.comp towerParent) pI.symm
  have pullback_ambient : (I.pullback (Q).topChart (V).index hI).comp towerParent =
      (I.comp (F)).pullback (Q).topChart (U).index hIF :=
    (CompatibleStrongHom.comp_pullback I (F) (Q).topChart (V).index (U).index hI hF hIF).symm
  have pullback_comp :=
    pullback_target.trans (pullback_domain.trans
      (pullback_parent.trans (pullback_source.trans pullback_ambient)))
  let H := chartDomain_hasAllLocalDomains K M a T
  have hcomp := CompatibleStrongHom.fromChartPullback_comp (Q) H (R).topChart ψ J (U).index hJ
  have hreconstruct :=
    CompatibleStrongHom.fromChartPullback_eq (Q) H («B» := E) (U).index (I.comp (F)) hIF
  have hcongr := congrArg (fun p : BoundedAlgHom M ((E).atlas.algebra (U).index) (V).algebra =>
    CompatibleStrongHom.fromChartPullback (Q) H («B» := E) (U).index p) pullback_comp
  exact hcomp.trans (hcongr.trans hreconstruct)

end Langlands.Analytic.IndexedAffinoidAtlas.GroundFieldExtension
