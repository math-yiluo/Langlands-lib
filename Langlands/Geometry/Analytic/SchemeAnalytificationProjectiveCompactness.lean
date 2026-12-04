import Langlands.Geometry.Analytic.SchemeAnalytificationExtensionPoints
import Langlands.Geometry.Analytic.SchemeAnalytificationFiniteProperness
import Langlands.Geometry.Analytic.AffineAnalytificationQuotientRadii
import Langlands.AlgebraicGeometry.ProjectiveSpace.PointComparison
import Langlands.AlgebraicGeometry.ProjectiveSpace.BaseChange
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Compactness of the analytification of a projective scheme -/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option quotPrecheck false

namespace Langlands.Analytic.SchemeAnalytification

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.ProjectiveSpace
open AffinoidPoints AffineSchemeAnalytification AffineAnalytification
open AnalyticAffineSpace (one_le_radius radius)
open P2MW.S_AlgebraicGeometry_ProjSpace_isPullback_map.AlgebraicGeometry.ProjSpace
  (awayChartEquiv awayChartEquiv_X)

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (n : ℕ)

local notation "π" => projectiveSpaceToSpec K n
local notation "A" j:max => HomogeneousLocalization.Away (projectiveSpaceGrading K n) (MvPolynomial.X j)
local notation "inclusion" j:max => (affineOpenCover K n).openCover.f j
local notation "ratio" j:max k:max => _root_.AlgebraicGeometry.ProjSpace.ratio K n j k

private def coordinateOpen (j : Fin (n + 1)) : (ProjectiveSpace K n).affineOpens :=
  ⟨(inclusion j).opensRange, isAffineOpen_opensRange (inclusion j)⟩

local notation "U" j:max => coordinateOpen K n j
local notation "C" j:max => CoordinateRing (structureMap π (U j))

private def coordinateSpecIso (j : Fin (n + 1)) : Spec (CommRingCat.of (A j)) ≅
    Spec (CommRingCat.of (C j)) :=
  (inclusion j).isoOpensRange ≪≫ coordinateIso (structureMap π (U j))

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem coordinateSpecIso_over (j : Fin (n + 1)) :
    (coordinateSpecIso K n j).hom ≫ Spec.algebraMap K (C j) = Spec.algebraMap K (A j) := by
  rw [coordinateSpecIso, Iso.trans_hom, Category.assoc, coordinateIso_hom_over]
  change (inclusion j).isoOpensRange.hom ≫ (inclusion j).opensRange.ι ≫ π = _
  rw [Scheme.Hom.isoOpensRange_hom_ι_assoc]
  exact affineOpenCover_comp_toSpec K n j

private def coordinateRingIso (j : Fin (n + 1)) : CommRingCat.of (C j) ≅ CommRingCat.of (A j) :=
  (Spec.fullyFaithful.preimageIso (coordinateSpecIso K n j)).unop

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem spec_coordinateRingIso (j : Fin (n + 1)) :
    Spec.map (coordinateRingIso K n j).hom = (coordinateSpecIso K n j).hom := by
  change Scheme.Spec.map (Spec.fullyFaithful.preimage (coordinateSpecIso K n j).hom) = _
  exact Spec.fullyFaithful.map_preimage _

private def coordinateAlgIso (j : Fin (n + 1)) : C j ≃ₐ[K] A j := by
  apply AlgEquiv.ofRingEquiv (f := (coordinateRingIso K n j).commRingCatIsoToRingEquiv)
  intro x
  have h := coordinateSpecIso_over K n j
  rw [← spec_coordinateRingIso] at h
  have e : CommRingCat.ofHom (algebraMap K (C j)) ≫ (coordinateRingIso K n j).hom =
      CommRingCat.ofHom (algebraMap K (A j)) := by
    apply Spec.map_injective
    simpa only [Spec.map_comp] using h
  exact congrArg (fun k : CommRingCat.of K ⟶ CommRingCat.of (A j) => k x) e

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem spec_coordinateAlgIso_comp (j : Fin (n + 1)) :
    Spec.map (CommRingCat.ofHom (coordinateAlgIso K n j).toAlgHom.toRingHom) ≫
      affineOpenMap (U j) = inclusion j := by
  change Spec.map (coordinateRingIso K n j).hom ≫ _ = _
  rw [spec_coordinateRingIso]
  change (inclusion j).isoOpensRange.hom ≫
      ((U j : (ProjectiveSpace K n).Opens) : Scheme).isoSpec.hom ≫
      ((U j : (ProjectiveSpace K n).Opens) : Scheme).isoSpec.inv ≫
      (U j : (ProjectiveSpace K n).Opens).ι = _
  rw [Iso.hom_inv_id_assoc]
  exact Scheme.Hom.isoOpensRange_hom_ι (inclusion j)

/-- The projective affine chart presented by the coordinate ratios with denominator `X_j`. -/
def projectiveChartPresentation (j : Fin (n + 1)) : FinitePolynomialPresentation K (C j) :=
  let e := (MvPolynomial.renameEquiv K (finSuccAboveEquiv j)).trans
    (awayChartEquiv (S := K) n j)
  let e' := e.trans (coordinateAlgIso K n j).symm
  ⟨n, e'.toAlgHom, e'.surjective⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem projectiveChartPresentation_X (j : Fin (n + 1)) (k : Fin n) :
    (projectiveChartPresentation K n j).map (MvPolynomial.X k) =
      (coordinateAlgIso K n j).symm (ratio j (finSuccAboveEquiv j k).1) := by
  change (coordinateAlgIso K n j).symm
    (awayChartEquiv (S := K) n j (MvPolynomial.rename (finSuccAboveEquiv j) (MvPolynomial.X k))) = _
  rw [MvPolynomial.rename_X, awayChartEquiv_X]

variable {L : Type u} [NormedField L] [NormedAlgebra K L]

private def normalizedChartMap (a : Fin (n + 1) → L) (j : Fin (n + 1)) :
    A j →ₐ[K] L :=
  let e := awayChartEquiv (S := K) n j
  (MvPolynomial.aeval (fun k : {k : Fin (n + 1) // k ≠ j} => a k.1 / a j)).comp e.symm.toAlgHom

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem normalizedChartMap_ratio (a : Fin (n + 1) → L) (j : Fin (n + 1))
    (h : a j ≠ 0) (k : Fin (n + 1)) : normalizedChartMap K n a j (ratio j k) = a k / a j := by
  classical
  by_cases hk : k = j
  · subst k
    rw [_root_.AlgebraicGeometry.ProjSpace.ratio_self, map_one, div_self h]
  · let e := awayChartEquiv (S := K) n j
    have he : e (MvPolynomial.X ⟨k, hk⟩) = ratio j k :=
      awayChartEquiv_X (S := K) n j ⟨k, hk⟩
    change MvPolynomial.aeval (fun l : {l : Fin (n + 1) // l ≠ j} => a l.1 / a j)
      (e.symm (ratio j k)) = _
    rw [← he, AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem schemePoint_projectiveChart (j : Fin (n + 1)) (φ : A j →ₐ[K] L) :
    schemePoint (U j) (φ.comp (coordinateAlgIso K n j).toAlgHom) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ inclusion j := by
  rw [schemePoint_comp, schemePoint]
  exact congrArg (fun g => Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g)
    (spec_coordinateAlgIso_comp K n j)

local notation "presentationAt" j:max => projectiveChartPresentation K n j
local notation "standardAt" j:max => chartPresentation K π (U j)

private def boundedChartToLocal (j : Fin (n + 1)) :
    BanachSpectrum (algebra K (presentationAt j) 0) → LocalSpace K π (U j) :=
  (baseMap K (standardAt j) (presentationAt j) (AlgHom.id K (C j))) ∘
    AffineAnalytification.chart K (presentationAt j) 0

/-- The image of the radius-one affinoid chart in projective analytification. -/
def projectiveBoundedChart (j : Fin (n + 1)) : Set (Space K π) :=
  Set.range ((ι K π (U j)) ∘ boundedChartToLocal K n j)

private theorem isCompact_projectiveBoundedChart (j : Fin (n + 1)) :
    IsCompact (projectiveBoundedChart K n j) :=
  isCompact_range ((ι K π (U j)).continuous.comp
    ((baseMap K (standardAt j) (presentationAt j) (AlgHom.id K (C j))).continuous.comp
      (continuous_chart K (presentationAt j) 0)))

private theorem mem_range_boundedChartToLocal (j : Fin (n + 1)) (y : LocalSpace K π (U j))
    (h : ∀ k, pointSeminorm K (standardAt j) y ((presentationAt j).map (MvPolynomial.X k)) ≤ 1) :
    y ∈ Set.range (boundedChartToLocal K n j) := by
  let z := baseMap K (presentationAt j) (standardAt j) (AlgHom.id K (C j)) y
  obtain ⟨s, hs⟩ := (mem_range_chart_iff_generator_bounds K (presentationAt j) 0 z).2 (by
    intro k
    change pointSeminorm K (presentationAt j)
      (baseMap K (presentationAt j) (standardAt j) (AlgHom.id K (C j)) y) _ ≤ radius K 0
    rw [pointSeminorm_baseMap, AlgHom.id_apply]
    exact (h k).trans (one_le_radius K 0))
  refine ⟨s, ?_⟩
  change baseMap K (standardAt j) (presentationAt j) (AlgHom.id K (C j))
    (AffineAnalytification.chart K (presentationAt j) 0 s) = y
  rw [hs]
  apply SeminormComparison.pointSeminorm_injective K (standardAt j)
  apply MulRingSeminorm.ext
  intro a
  simp only [z, pointSeminorm_baseMap, AlgHom.id_apply]

/-- The bounded affine charts cover the projective analytification. Choose a homogeneous
coordinate of maximal absolute value in a residue field realizing the analytic point. -/
theorem exists_mem_projectiveBoundedChart (x : Space K π) :
    ∃ j, x ∈ projectiveBoundedChart K n j := by
  classical
  obtain ⟨i, y, rfl⟩ : ∃ i : Fin (n + 1), ∃ y, ι K π (U i) y = x := by
    let cover := (affineOpenCover K n).openCover
    refine ⟨cover.idx (center K π x), ?_⟩
    rw [← Set.mem_range, ← OpenGluing.range_ι]
    exact cover.covers (center K π x)
  obtain ⟨L, nL, aL, φ, hy⟩ := exists_chartExtensionPoint K π (U i) y
  let _ : NormedField L := nL
  let _ : NormedAlgebra K L := aL
  let φi := φ.comp (coordinateAlgIso K n i).symm.toAlgHom
  let a : Fin (n + 1) → L := fun k => φi (ratio i k)
  have hi : a i = 1 := by
    dsimp only [a]
    rw [_root_.AlgebraicGeometry.ProjSpace.ratio_self, map_one]
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖a k‖) Finset.univ_nonempty
  have hjpos : 0 < ‖a j‖ := by
    have ge := hj i (Finset.mem_univ _)
    rw [hi, norm_one] at ge
    exact zero_lt_one.trans_le ge
  let hjne := norm_pos_iff.mp hjpos
  let φj := normalizedChartMap K n a j
  have hj_eq (k : Fin (n + 1)) : φj (ratio j k) = a k / a j :=
    normalizedChartMap_ratio K n a j hjne k
  have he := _root_.AlgebraicGeometry.ProjSpace.specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq
    K n L a i j (hi ▸ isUnit_one) (isUnit_iff_ne_zero.mpr hjne) φi φj
    (fun k => by rw [hi, mul_one]; rfl)
    (fun k => (congrArg (fun b => b * a j) (hj_eq k)).trans (div_mul_cancel₀ _ hjne))
  let φ' := φj.comp (coordinateAlgIso K n j).toAlgHom
  have hφ : φi.comp (coordinateAlgIso K n i).toAlgHom = φ := by
    apply AlgHom.ext
    intro z
    change φ ((coordinateAlgIso K n i).symm (coordinateAlgIso K n i z)) = φ z
    rw [AlgEquiv.symm_apply_apply]
  have hφ' : schemePoint (U i) φ = schemePoint (U j) φ' := by
    calc
      _ = schemePoint (U i) (φi.comp (coordinateAlgIso K n i).toAlgHom) :=
        congrArg (schemePoint (U i)) hφ.symm
      _ = _ := (schemePoint_projectiveChart K n i φi).trans
        (he.trans (schemePoint_projectiveChart K n j φj).symm)
  let y' := chartExtensionPoint K π (U j) φ'
  have hxy : ι K π (U i) y = ι K π (U j) y' := by
    rw [hy]
    exact ι_chartExtensionPoint_eq K π (U i) (U j) φ φ' hφ'
  obtain ⟨s, hs⟩ := mem_range_boundedChartToLocal K n j y' (by
    intro k
    rw [show y' = chartExtensionPoint K π (U j) φ' from rfl, pointSeminorm_chartExtensionPoint,
      projectiveChartPresentation_X]
    change ‖φj ((coordinateAlgIso K n j) ((coordinateAlgIso K n j).symm
      (ratio j (finSuccAboveEquiv j k).1)))‖ ≤ 1
    rw [AlgEquiv.apply_symm_apply, hj_eq, norm_div]
    exact (div_le_one hjpos).2 (hj _ (Finset.mem_univ _)))
  exact ⟨j, s, (congrArg (ι K π (U j)) hs).trans hxy.symm⟩

/-- A finite cover by bounded projective charts makes the analytification compact. -/
theorem compactSpace_projectiveAnalytification : CompactSpace (Space K π) := by
  constructor
  have h : (⋃ j, projectiveBoundedChart K n j) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (exists_mem_projectiveBoundedChart K n x)
  rw [← h]
  exact isCompact_iUnion (isCompact_projectiveBoundedChart K n)

/-- The analytification of an H-projective scheme over the analytic field is compact. -/
theorem compactSpace_analytification_of_isHProjective {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f] (h : IsHProjective f) :
    CompactSpace (Space K f) := by
  obtain ⟨n, g, hg, hgf⟩ := h
  let : IsClosedImmersion g := hg
  let : CompactSpace (Space K (projectiveSpaceToSpec K n)) :=
    compactSpace_projectiveAnalytification K n
  have hproper := isProperMap_analytification_of_finite K f (projectiveSpaceToSpec K n) g hgf
  exact ⟨by simpa only [Set.preimage_univ] using hproper.isCompact_preimage isCompact_univ⟩

end Langlands.Analytic.SchemeAnalytification
