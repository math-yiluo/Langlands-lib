import Langlands.Covering.KazhdanPatterson.KPRankTwoTruncatedSeries
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicCanonicalL2Smoothing

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.Global.ArthurParabolicSpaces

open MeasureTheory Filter Langlands.Global.RestrictionSplitCentre
open scoped _root_.Topology ENNReal

section Transport
variable {X Y Z J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {m : Measure Y} {n : Measure Z} {σ : Measure X} {e : Y → Z}

theorem SeriesIntegrable.comp {p : J → Z → ℂ} (hp : SeriesIntegrable n p)
    (he : MeasurePreserving e m n) : SeriesIntegrable m (fun j y => p j (e y)) := by
  refine ⟨lt_of_eq_of_lt (tsum_congr fun j => ?_) hp.1,
    fun j => he.integrable_comp_of_integrable (hp.2 j)⟩
  have h := (hp.2 j).aemeasurable.enorm
  rw [← he.map_eq] at h ⊢
  exact (lintegral_map' h he.measurable.aemeasurable).symm

theorem cutoffSeries_image [SFinite m] [SFinite σ] (he : MeasurePreserving e m n)
    (hem : MeasurableEmbedding e) (s : Set Y) {p : J → Z × X → ℂ}
    (hp : SeriesIntegrable ((n.restrict (e '' s)).prod σ) p) :
    SeriesIntegrable ((m.restrict s).prod σ) (fun j z => p j (e z.1, z.2)) ∧
      cutoffSeries (m.restrict s) σ (fun j z => p j (e z.1, z.2)) =
        cutoffSeries (n.restrict (e '' s)) σ p := by
  have h := he.restrict_image_emb hem s
  refine ⟨hp.comp (h.prod (MeasurePreserving.id σ)), tsum_congr fun j => ?_⟩
  exact integral_congr_ae (ae_of_all _ fun x => h.integral_comp hem (fun y => p j (y, x)))

end Transport

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

variable (α : characterLattice T) (Y : V T)
variable (hα : simpleRelativeRoots i ν = {α}) (hY : 0 < RealTorusSpace.eval T α Y)
local notation "Z" => quotientCutoff hi hK hρ α Y
variable [IsAffine G.X.left]
local notation "φ" => canonicalNormOneQuotientHomeomorph F G hG
local notation "dQ" => normOneRationalQuotientHaarMeasure F G
local notation "dC" => canonicalMeasure F G

/-- The image of the norm-one height cutoff in the quotient by the positive centre. -/
def canonicalHeightCutoff (R : ℝ) : Set (CanonicalQuotient F G) := φ '' Z R
local notation "C" => canonicalHeightCutoff hG hi hK hρ α Y

include hν D hα hY in
theorem isCompact_canonicalHeightCutoff (R : ℝ) : IsCompact (C R) :=
  (isCompact_quotientCutoff hG hi hν D hK hρ α Y hα hY R).image (φ).continuous

omit [Mono i.hom.hom.left] in
theorem measurableSet_canonicalHeightCutoff (R : ℝ) : MeasurableSet (C R) := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  exact (φ).toMeasurableEquiv.measurableEmbedding.measurableSet_image'
    (isClosed_quotientCutoff hi hK hρ α Y R).measurableSet

include hν hα hY in
theorem tendsto_canonicalHeightCutoff_compl :
    Tendsto (fun R => dC (C R)ᶜ) atTop (𝓝 0) := by
  let : IsFiniteMeasure dC := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  obtain ⟨c, hc⟩ := exists_commonCuspHeight hG hi hν hK hρ Y (by simpa [hα] using hY)
  have hs : Antitone fun R => (C R)ᶜ := by
    intro r s hrs
    refine compl_subset_compl.mpr (image_mono ?_)
    intro q hq δ hδ
    exact (hq δ hδ).trans (mul_le_mul_of_nonneg_right hrs hY.le)
  have he : (⋂ R, (C R)ᶜ) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨q, rfl⟩ := (φ).surjective y
    obtain ⟨R, hR⟩ := (eventually_mem_quotientCutoff hi hK hρ α Y hα hY hc q).exists
    exact (mem_iInter.mp hy R) ⟨q, hR, rfl⟩
  have ht := tendsto_measure_iInter_atTop («μ» := dC)
    (fun R => (measurableSet_canonicalHeightCutoff hG hi hK hρ α Y R).compl.nullMeasurableSet)
    hs ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  exact ht

variable {X J : Type*} [MeasurableSpace X] {σ : Measure X} [SFinite σ]

omit [Mono i.hom.hom.left] in
theorem canonicalHeightCutoff_series (R : ℝ) {p : J → CanonicalQuotient F G × X → ℂ}
    (hp : SeriesIntegrable (((dC).restrict (C R)).prod σ) p) :
    SeriesIntegrable (((dQ).restrict (Z R)).prod σ) (fun j z => p j (φ z.1, z.2)) ∧
      cutoffSeries ((dQ).restrict (Z R)) σ (fun j z => p j (φ z.1, z.2)) =
        cutoffSeries ((dC).restrict (C R)) σ p := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  exact cutoffSeries_image (measurePreserving_canonicalNormOneQuotientHomeomorph F G hG)
    (φ).toMeasurableEquiv.measurableEmbedding (Z R) hp

end Langlands.KazhdanPatterson.RankTwoMoments
