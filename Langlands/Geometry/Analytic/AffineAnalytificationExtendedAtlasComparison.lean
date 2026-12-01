import Langlands.Geometry.Analytic.AffineAnalytificationExtendedAtlasPoints
import Langlands.Geometry.Analytic.AffineAnalytificationLocalizedFunctorialityProof
import Langlands.Geometry.Analytic.CompatibleStrongQuasiIsomorphisms
import Langlands.Geometry.Analytic.GeneralizedAffinoid.DomainRelativeRepresentation
import Langlands.Geometry.Analytic.LocalizedGroundFieldExtension
import Langlands.Geometry.Analytic.ReindexedSaturationComparison

/-! # Strong comparison for scalar extension of the affine analytification atlas -/

noncomputable section

open CategoryTheory Set Topology
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Analytic.AffineAnalytification

open AffinoidAtlasPresentation PresentedAffinoidAlgebra AnalyticAffineSpace

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (L : Type v) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [NormedAlgebra K L] {A : Type w} [CommRing A] [Algebra K A]
  (P : FinitePolynomialPresentation K A)

local notation "Q" => baseChangePresentation K L P
local notation "sourceAtlas" => IndexedAffinoidAtlas.GroundFieldExtension.presentation K L (atlas K P)
local notation "targetAtlas" => presentation L Q
local notation "pointComparison" => extendedAtlasBaseChangeHomeomorph K L P
local notation "rK" m:max => AnalyticAffineSpace.polyradius K P.arity m
local notation "rL" k:max => AnalyticAffineSpace.polyradius L P.arity k

private def extendedRadiusDomain (i : ChartIndex K P) (k : ℕ)
    (h : ∀ t, (rK i.val) t ≤ (rL k) t) : Domain L (algebra L Q k) where
  algebra := (sourceAtlas).atlas.algebra i
  baseMap := (chartBaseChangeEquiv K L P (rK i.val)).symm.toBoundedAlgHom.comp
    (PolynomialLocus.restriction Q (rL k) (rK i.val) h)
  locus := {x | ∀ t : Fin P.arity, x (coordinate L (algebra L Q k) t) ≤ (rK i.val) t}
  represents := (PolynomialLocus.represents_restriction Q (rL k) (rK i.val) h).postcomp_equiv
    (chartBaseChangeEquiv K L P (rK i.val)).symm

private theorem extendedRadiusDomain_chart (i : ChartIndex K P) (k : ℕ)
    (h : ∀ t, (rK i.val) t ≤ (rL k) t) (x : BanachSpectrum ((sourceAtlas).atlas.algebra i)) :
    chart L Q k ((extendedRadiusDomain K L P i k h).spectrumMap x) =
      pointComparison ((sourceAtlas).atlas.chart i x) := by
  apply SeminormComparison.pointSeminorm_injective L Q
  ext a
  have eval := gluedBaseChangeMap_chart_eval K L P i.val x a
  rw [pointSeminorm_chart, chartSeminorm_apply]
  change x ((chartBaseChangeEquiv K L P (rK i.val)).symm
    (PolynomialLocus.restriction Q (rL k) (rK i.val) h
      (PolynomialLocus.algebraMap Q (rL k) a))) = _
  rw [PolynomialLocus.restriction_algebraMap]
  exact eval.symm

private theorem extendedRadiusDomain_coordinate (i : ChartIndex K P) (k : ℕ)
    (h : ∀ t, (rK i.val) t ≤ (rL k) t) (t : Fin P.arity) :
    (extendedRadiusDomain K L P i k h).baseMap (coordinate L (algebra L Q k) t) =
      coordinate L ((sourceAtlas).atlas.algebra i) t := by
  let e := chartBaseChangeEquiv K L P (rK i.val)
  apply e.injective
  change e (e.symm (PolynomialLocus.restriction Q (rL k) (rK i.val) h
    (coordinate L (algebra L Q k) t))) = _
  rw [BoundedAlgEquiv.apply_symm_apply]
  exact (PolynomialLocus.restriction_coordinate Q (rL k) (rK i.val) h t).trans
    (chartBaseChangeEquiv_coordinate K L P (rK i.val) t).symm

private theorem exists_commonRadius (i : ChartIndex K P) (j : ChartIndex L Q) :
    ∃ k : ℕ, (∀ t, (rK i.val) t ≤ (rL k) t) ∧ j.val ≤ k := by
  obtain ⟨k, hk⟩ := exists_radius_gt L (radius K i.val)
  refine ⟨Nat.max k j.val, ?_, Nat.le_max_right k j.val⟩
  intro t
  exact hk.le.trans (polyradius_le L P.arity (Nat.le_max_left k j.val) t)

private abbrev commonRadius (i : ChartIndex K P) (j : ChartIndex L Q) : ℕ :=
  Classical.choose (exists_commonRadius K L P i j)

private abbrev sourceDomain (i : ChartIndex K P) (j : ChartIndex L Q) :=
  extendedRadiusDomain K L P i (commonRadius K L P i j)
    (Classical.choose_spec (exists_commonRadius K L P i j)).1

private abbrev targetDomain (i : ChartIndex K P) (j : ChartIndex L Q) :
    Domain L (algebra L Q (commonRadius K L P i j)) :=
  (chartSystem L Q).toDomain (i := j.val) (j := commonRadius K L P i j)
    (Classical.choose_spec (exists_commonRadius K L P i j)).2

private def compareDomains (i : ChartIndex K P) (j : ChartIndex L Q)
    (h : pointComparison '' range ((sourceAtlas).atlas.chart i) ⊆
      range ((targetAtlas).atlas.chart j)) :
    sourceDomain K L P i j ⟶ targetDomain K L P i j := by
  let S := sourceDomain K L P i j
  let T := targetDomain K L P i j
  refine Domain.inclusionOfSubset S T ?_
  intro z hz
  have hS : z ∈ range S.spectrumMap := S.represents.2.1.symm ▸ hz
  obtain ⟨x, rfl⟩ := hS
  obtain ⟨y, hy⟩ := h ⟨_, ⟨x, rfl⟩, rfl⟩
  let k := commonRadius K L P i j
  have e : T.spectrumMap y = S.spectrumMap x := by
    apply (chartSystem L Q).chart_injective k
    exact (chart_pull L Q (Classical.choose_spec (exists_commonRadius K L P i j)).2 y).trans
      (hy.trans (extendedRadiusDomain_chart K L P i k _ x).symm)
  exact e ▸ T.represents.hasImageIn y

private theorem compareDomains_coordinate (i : ChartIndex K P) (j : ChartIndex L Q)
    (h : pointComparison '' range ((sourceAtlas).atlas.chart i) ⊆
      range ((targetAtlas).atlas.chart j)) (t : Fin P.arity) :
    (compareDomains K L P i j h).restriction (coordinate L ((targetAtlas).atlas.algebra j) t) =
      coordinate L ((sourceAtlas).atlas.algebra i) t := by
  let f := compareDomains K L P i j h
  let T := targetDomain K L P i j
  let k := commonRadius K L P i j
  let a := coordinate L (algebra L Q k) t
  have eq : T.baseMap a = coordinate L ((targetAtlas).atlas.algebra j) t :=
    PolynomialLocus.restriction_coordinate Q (rL k) (rL j.val)
      (polyradius_le L P.arity (Classical.choose_spec (exists_commonRadius K L P i j)).2) t
  exact (congrArg f.restriction eq).symm.trans
    ((congrArg (fun g => g a) f.comp_baseMap).trans (extendedRadiusDomain_coordinate K L P i k _ t))

private theorem sourceRestriction_coordinate (i j : ChartIndex K P)
    (h : range ((sourceAtlas).atlas.chart i) ⊆ range ((sourceAtlas).atlas.chart j)) (t : Fin P.arity) :
    (sourceAtlas).atlas.restriction i j h (coordinate L ((sourceAtlas).atlas.algebra j) t) =
      coordinate L ((sourceAtlas).atlas.algebra i) t := by
  let hb := (IndexedAffinoidAtlas.GroundFieldExtension.range_chart_subset_iff K L (atlas K P) i j).mp h
  let hi := (selected_range_subset_iff K P i j).mp hb
  change GroundFieldExtension.map K L (restriction K P hi)
    (coordinate L ((sourceAtlas).atlas.algebra j) t) = _
  exact (GroundFieldExtension.map_coordinate (L := L) (restriction K P hi) t).trans
    ((congrArg (GroundFieldExtension.iota K L (algebra K P i.val))
      (PolynomialLocus.restriction_coordinate P (rK j.val) (rK i.val) (polyradius_le K P.arity hi) t)).trans
        (GroundFieldExtension.iota_coordinate K L (algebra K P i.val) t))

/-- A strong analytic comparison using the actual bounded representations of
both charts in a common larger base-changed chart. -/
def extendedAtlasBaseChangeStrongHom : StrongHom (sourceAtlas) (targetAtlas) where
  baseMap := ⟨pointComparison, (pointComparison).continuous⟩
  target_exists i := by
    let j := representative L Q 0
    let k := commonRadius K L P i j
    refine ⟨representative L Q k, ?_⟩
    change pointComparison '' range ((sourceAtlas).atlas.chart i) ⊆
      range (chart L Q (representative L Q k).val)
    rw [range_representative]
    rintro z ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(sourceDomain K L P i j).spectrumMap x, extendedRadiusDomain_chart K L P i k _ x⟩
  pullback i j h := (compareDomains K L P i j h).restriction
  chart_comm i j h x := by
    let k := commonRadius K L P i j
    let f := compareDomains K L P i j h
    let hk := (Classical.choose_spec (exists_commonRadius K L P i j)).2
    change chart L Q j.val (f.spectrumMap x) = pointComparison ((sourceAtlas).atlas.chart i x)
    exact (chart_pull L Q hk _).symm.trans
      ((congrArg (chart L Q k) (f.spectrumMap_over_base x)).trans
        (extendedRadiusDomain_chart K L P i k _ x))
  restriction_comm i i' j j' hi hj h h' := by
    apply hom_ext_coordinate
    intro t
    let s := (sourceAtlas).atlas.restriction i i' hi
    let r := (targetAtlas).atlas.restriction j j' hj
    let f := (compareDomains K L P i j h).restriction
    let g := (compareDomains K L P i' j' h').restriction
    let x := coordinate L ((targetAtlas).atlas.algebra j') t
    change s (g x) = f (r x)
    have hs := (congrArg s (compareDomains_coordinate K L P i' j' h' t)).trans
      (sourceRestriction_coordinate K L P i i' hi t)
    have hr := (congrArg f
      (LocalizedFunctorialityComparison.OriginalStrongMaps.atlas_restriction_coordinate Q j j' hj t)).trans
        (compareDomains_coordinate K L P i j h t)
    exact hs.trans hr.symm

/-- On every admissible pair the strong comparison pulls back the original
polynomial algebra leg by its canonical embedding into the extended chart. -/
theorem extendedAtlasBaseChangeStrongHom_pullback_algebraMap (i : ChartIndex K P)
    (j : ChartIndex L Q)
    (h : (extendedAtlasBaseChangeStrongHom K L P).baseMap '' range ((sourceAtlas).atlas.chart i) ⊆
      range ((targetAtlas).atlas.chart j)) (a : A) :
    (extendedAtlasBaseChangeStrongHom K L P).pullback i j h
      (PolynomialLocus.algebraMap Q (rL j.val) ((1 : L) ⊗ₜ[K] a)) =
      GroundFieldExtension.iota K L (algebra K P i.val)
        (PolynomialLocus.algebraMap P (rK i.val) a) := by
  let f := compareDomains K L P i j h
  let S := sourceDomain K L P i j
  let T := targetDomain K L P i j
  let k := commonRadius K L P i j
  let b := (1 : L) ⊗ₜ[K] a
  let x := PolynomialLocus.algebraMap Q (rL k) b
  have ht : T.baseMap x = PolynomialLocus.algebraMap Q (rL j.val) b :=
    PolynomialLocus.restriction_algebraMap Q (rL k) (rL j.val)
      (polyradius_le L P.arity (Classical.choose_spec (exists_commonRadius K L P i j)).2) b
  have hs : S.baseMap x = GroundFieldExtension.iota K L (algebra K P i.val)
      (PolynomialLocus.algebraMap P (rK i.val) a) := by
    let e := chartBaseChangeEquiv K L P (rK i.val)
    apply e.injective
    change e (e.symm (PolynomialLocus.restriction Q (rL k) (rK i.val) _ x)) = _
    rw [BoundedAlgEquiv.apply_symm_apply]
    exact (PolynomialLocus.restriction_algebraMap Q (rL k) (rK i.val) _ b).trans
      (chartBaseChangeEquiv_algebraMap K L P (rK i.val) a).symm
  exact (congrArg f.restriction ht).symm.trans
    ((congrArg (fun g => g x) f.comp_baseMap).trans hs)

/-- Every bounded comparison retains the full relative domain representation. -/
theorem extendedAtlasBaseChangeStrongHom_isQuasiIso :
    (extendedAtlasBaseChangeStrongHom K L P).IsQuasiIso := by
  let f := extendedAtlasBaseChangeStrongHom K L P
  refine ⟨(pointComparison).isHomeomorph, ?_⟩
  intro i j h
  rw [← f.range_pullback i j h]
  exact (targetDomain K L P i j).represents_relative (sourceDomain K L P i j)
    (compareDomains K L P i j h)

/-- The bounded comparison has compatible pullbacks and therefore extends to
all full local domains under saturation. -/
def extendedAtlasBaseChangeCompatibleHom : CompatibleStrongHom (sourceAtlas) (targetAtlas) where
  toStrongHom := extendedAtlasBaseChangeStrongHom K L P
  compatible := (extendedAtlasBaseChangeStrongHom K L P).hasLocallyCompatiblePullbacks_iff.mpr
    ((extendedAtlasBaseChangeStrongHom K L P).hasCoherentPullbacks_of_hasDirectedCharts
      (atlas_hasDirectedCharts L Q))

/-- The full comparison identifies the saturation of the extended original
atlas with the localized affine analytification of the algebraic base change. -/
def extendedAtlasBaseChangeIso :
    SaturatedAtlasPresentation.localizationFunctor.obj (SaturatedAtlasPresentation.ofSaturation (sourceAtlas)) ≅
      localized L Q :=
  let f : (⟨sourceAtlas⟩ : CompatibleAtlasPresentation.{v, v, 0} L) ⟶ ⟨targetAtlas⟩ :=
    extendedAtlasBaseChangeCompatibleHom K L P
  SaturatedAtlasPresentation.localizedQuasiIso (CompatibleAtlasPresentation.saturationFunctor.map f)
    ((CompatibleAtlasPresentation.quasiIsomorphisms_saturationFunctor_map_iff f).mpr
      (extendedAtlasBaseChangeStrongHom_isQuasiIso K L P))

section SmallFields

variable (K₀ L₀ : Type) [NontriviallyNormedField K₀] [IsUltrametricDist K₀] [CompleteSpace K₀]
  [NontriviallyNormedField L₀] [IsUltrametricDist L₀] [CompleteSpace L₀] [NormedAlgebra K₀ L₀]
  {B : Type w} [CommRing B] [Algebra K₀ B] (P₀ : FinitePolynomialPresentation K₀ B)

/-- Over small ground fields the affine comparison starts from the actual
localized scalar-extension functor. The reverse saturation comparison is
a compatible quasi-isomorphism and stays one after extending scalars. -/
def localizedScalarExtensionBaseChangeIso :
    (GroundFieldExtension.localizedFunctor K₀ L₀).obj (localized K₀ P₀) ≅
      localized L₀ (baseChangePresentation K₀ L₀ P₀) := by
  let A₀ := presentation K₀ P₀
  let f : CompatibleStrongHom A₀.saturatedPresentation A₀ :=
    A₀.compatibleFromSaturationReindex (Equiv.refl A₀.atlas.Index)
  let g := GroundFieldExtension.compatibleMap K₀ L₀ f
  have hf : f.toStrongHom.IsQuasiIso :=
    A₀.isQuasiIso_fromSaturationReindex (Equiv.refl A₀.atlas.Index)
  have hg : g.toStrongHom.IsQuasiIso :=
    GroundFieldExtension.groundFieldExtensionQuasiIso K₀ L₀ f hf
  let e := eqToIso (GroundFieldExtension.localizationFunctor_localizedFunctor K₀ L₀)
  exact e.app (saturated K₀ P₀) ≪≫
    SaturatedAtlasPresentation.localizedQuasiIso (CompatibleAtlasPresentation.saturationFunctor.map g)
      ((CompatibleAtlasPresentation.quasiIsomorphisms_saturationFunctor_map_iff g).mpr hg) ≪≫
    extendedAtlasBaseChangeIso K₀ L₀ P₀

end SmallFields

end Langlands.Analytic.AffineAnalytification
