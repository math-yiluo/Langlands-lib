import Langlands.Endoscopy.Weighted.FacetOriginReduction
import Langlands.Endoscopy.Weighted.FacetFixerTopologyProof
import Langlands.Endoscopy.Weighted.TameStage
import Langlands.GroupScheme.IntegralModel.AdicCongruenceTopology
import Langlands.GroupScheme.IntegralModel.CongruenceNeighborhoodBasisProof
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.GroupScheme.AffinePointRingPointComparison
import Langlands.GroupScheme.Rational.PointTopology
import Langlands.AlgebraicGeometry.PointTopology.AffineBaseChangeTopologyProof

/-! # Openness of the kernel of the reduction at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open CategoryTheory.Limits
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme
open LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie _root_.Topology

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace OriginKernel

section Points

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
private local instance : NormedAlgebra F K := spectralNorm.normedAlgebra F K

/-- The base change of an affine group scheme to the separable closure is affine
over the separable closure. -/
local instance originKernelAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- The base change of an affine group scheme to the separable closure is an affine
scheme. -/
local instance originKernelAffineScheme {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffine (extG G).X.left :=
  isAffine_of_isAffineHom (extG G).X.hom

/-- The evaluation topology on the points with coefficients in the separable
closure. -/
local instance originKernelGeometricTopology (G : GroupScheme (Spec (CommRingCat.of F))) :
    TopologicalSpace (GeometricLie.Points K G) :=
  @GroupScheme.affinePointsTopologicalSpace (CommRingCat.of F) G
    (CommAlgCat.of (CommRingCat.of F) K) (inferInstanceAs (TopologicalSpace K))

/-- The points with coefficients in the separable closure form a topological
group for the evaluation topology. -/
local instance originKernelGeometricTopologicalGroup
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :
    IsTopologicalGroup (GeometricLie.Points K G) :=
  @GroupScheme.affinePointsIsTopologicalGroup (CommRingCat.of F) G _
    (CommAlgCat.of (CommRingCat.of F) K) (inferInstanceAs (TopologicalSpace K))
    (inferInstanceAs (IsTopologicalRing K))

/-- The identification of identity-test sections with base-coefficient points is
continuous for the rational-point topology and the evaluation topology. -/
theorem continuous_sectionsCoeffEquiv {R : Type u} [CommRing R] [TopologicalSpace R]
    (G : GroupScheme (Spec (CommRingCat.of R))) [IsAffine G.X.left] :
    @Continuous (rationalPoints G) (G.affinePoints (CommAlgCat.of (CommRingCat.of R) R))
      (rationalPointTopology R G.X)
      (G.affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of R) R))
      (AffineWeil.sectionsCoeffEquiv R G) := by
  let _ : TopologicalSpace (rationalPoints G) := rationalPointTopology R G.X
  let _ : TopologicalSpace (G.affinePoints (CommAlgCat.of (CommRingCat.of R) R)) :=
    G.affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of R) R)
  refine (rationalPointsAffineHomeomorph G).continuous.congr fun p => ?_
  apply Over.OverMorphism.ext
  rw [rationalPointsAffineHomeomorph_left, AffineWeil.sectionsCoeffEquiv_left]

set_option maxHeartbeats 400000 in
/-- Rational points, viewed as points with coefficients in the separable
closure, depend continuously on the point. -/
theorem continuous_geometricPoint (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] :
    @Continuous (rationalPoints G) (GeometricLie.Points K G) (rationalPointTopology F G.X)
      (originKernelGeometricTopology G) (geometricPoint G) := by
  let _ : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let _ : TopologicalSpace (G.affinePoints (CommAlgCat.of (CommRingCat.of F) F)) :=
    G.affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of F) F)
  let _ : TopologicalSpace (GeometricLie.Points K G) := originKernelGeometricTopology G
  have hK : Continuous (CommAlgCat.ofHom (Algebra.ofId F K) :
      CommAlgCat.of (CommRingCat.of F) F ⟶ CommAlgCat.of (CommRingCat.of F) K) :=
    continuous_algebraMap F K
  have h2 := @GroupScheme.continuous_affinePointMap (CommRingCat.of F) G
    (CommAlgCat.of (CommRingCat.of F) F) (inferInstanceAs (TopologicalSpace F))
    (CommAlgCat.of (CommRingCat.of F) K) (inferInstanceAs (TopologicalSpace K))
    (CommAlgCat.ofHom (Algebra.ofId F K)) hK
  have h1 := continuous_sectionsCoeffEquiv G
  exact (h2.comp h1).congr fun z => rfl

set_option maxHeartbeats 200000 in
/-- Points with coefficients in the separable closure, read as sections of the
base change, depend continuously on the point. -/
theorem continuous_sectionsEquiv (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] :
    @Continuous (GeometricLie.Points K G) (rationalPoints (extG G))
      (originKernelGeometricTopology G) (rationalPointTopology K (extG G).X)
      (sectionsEquiv G) := by
  let _ : TopologicalSpace (rationalPoints (extG G)) := rationalPointTopology K (extG G).X
  have hι := (@GroupScheme.affinePointsRingPointHomeomorph (CommRingCat.of F) G
    (CommAlgCat.of (CommRingCat.of F) K) _ (inferInstanceAs (TopologicalSpace K))).continuous
  have hh : IsHomeomorph (ringPointBaseChangeEquiv F K K G.X) :=
    isHomeomorph_ringPointBaseChangeEquiv F K K G.X
  have hc := (rationalPointHomeomorph K (extG G).X).symm.continuous.comp (hh.continuous.comp hι)
  refine hc.congr fun y => ?_
  rw [Function.comp_apply, Function.comp_apply, affinePointsRingPointHomeomorph_apply]
  apply Over.OverMorphism.ext
  have hL : ((rationalPointHomeomorph K (extG G).X).symm
      (ringPointBaseChangeEquiv F K K G.X (y : RingPoint F G.X K))).left =
      (ringPointBaseChangeEquiv F K K G.X (y : RingPoint F G.X K)).left :=
    rationalPointEquiv_symm_left K (extG G).X _
  have hR : (sectionsEquiv G y).left = ((Lie.affineBaseChangeEquiv F K G K).symm y).left :=
    AffineWeil.sectionsCoeffEquiv_symm_left K (extG G) _
  rw [hL, hR]
  apply pullback.hom_ext
  · have h1 := Lie.affineBaseChangeEquiv_left F K G K ((Lie.affineBaseChangeEquiv F K G K).symm y)
    rw [MulEquiv.apply_symm_apply] at h1
    exact (ringPointBaseChangeEquiv_left_fst F K K G.X (y : RingPoint F G.X K)).trans h1
  · exact (Over.w (ringPointBaseChangeEquiv F K K G.X (y : RingPoint F G.X K))).trans
      (Over.w ((Lie.affineBaseChangeEquiv F K G K).symm y)).symm

end Points

section Coordinates

variable {R K' : Type u} [CommRing R] [IsDomain R] [Field K']
  [Algebra R K'] [IsFractionRing R K']
  {G : GroupScheme (Spec (CommRingCat.of K'))}

/-- The scheme of an integral model is affine. -/
local instance originKernelModelAffine (N : IntegralModel R K' G) : IsAffine N.group.X.left :=
  isAffine_of_isAffineHom N.group.X.hom

/-- The model coordinates of the generic point of an integral section are the
images of its integral coordinates. -/
theorem coordinateAlgHom_integralPointMap (N : IntegralModel R K' G)
    (s : N.integralSections) (a : AffineCoordinateRing R N.group.X) :
    N.coordinateAlgHom (N.integralPointMap s) a =
      algebraMap R K' (N.integralCoordinateAlgHom s a) := by
  rw [IntegralModel.coordinateAlgHom_apply, ← IntegralModel.genericModelPointEquiv_evaluation,
    IntegralModel.genericModelPointEquiv_integralPointMap, affineSchemePointEquiv_changeRing]
  rfl

end Coordinates

section Valuation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
private local instance : NormedAlgebra F K := spectralNorm.normedAlgebra F K

/-- An element of the separable closure of spectral norm less than one has
positive normalized valuation. -/
theorem ord_pos_of_norm_lt_one (z : K) (hz : ‖z‖ < 1) : 0 < ord z := by
  by_cases h0 : z = 0
  · subst h0
    rw [AddValuation.map_zero]
    exact WithTop.coe_lt_top _
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr h0
  have hs := LocalField.localLogScale_pos F
  have hc : 0 < -Real.log ‖z‖ / LocalField.localLogScale F :=
    div_pos (neg_pos.mpr (Real.log_neg hp hz)) hs
  have hle : (((-Real.log ‖z‖ / LocalField.localLogScale F : ℝ)) : WithTop ℝ) ≤ ord z := by
    rw [FixerTopology.le_ord_iff]
    exact le_of_eq (by rw [div_mul_cancel₀ _ hs.ne', neg_neg, Real.exp_log hp])
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hc) hle

/-- An integer of the separable closure of spectral norm less than one lies in
the maximal ideal. -/
theorem mem_maximalIdeal_of_norm_lt_one (z : sepClosureIntegers F) (hz : ‖(z : K)‖ < 1) :
    z ∈ IsLocalRing.maximalIdeal (sepClosureIntegers F) :=
  (IsLocalRing.residue_eq_zero_iff z).mp
    ((residue_eq_zero_iff_addValuation z).mpr (ord_pos_of_norm_lt_one (z : K) hz))

end Valuation

section Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
private local instance : NormedAlgebra F K := spectralNorm.normedAlgebra F K

local instance originKernelChartAffineBaseChange (C : Chart R P) :
    IsAffineHom (extG C.G).X.hom := by
  change IsAffineHom (Limits.pullback.snd C.G.X.hom (algebraBaseMap F K))
  infer_instance

local instance originKernelChartAffineScheme (C : Chart R P) : IsAffine (extG C.G).X.left :=
  isAffine_of_isAffineHom (extG C.G).X.hom

set_option maxHeartbeats 400000 in
/-- Conjugation of rational points by a fixed geometric point, read in the
sections of the base change, is continuous. -/
theorem continuous_conjugate (C : Chart R P) (g : GeometricLie.Points K C.G) :
    @Continuous (rationalPoints C.G) (rationalPoints (extG C.G))
      (rationalPointTopology F C.G.X) (rationalPointTopology K (extG C.G).X)
      (Chart.OriginModel.conjugate (C := C) g) := by
  let _ : TopologicalSpace (rationalPoints C.G) := rationalPointTopology F C.G.X
  let _ : TopologicalSpace (rationalPoints (extG C.G)) := rationalPointTopology K (extG C.G).X
  let _ : TopologicalSpace (GeometricLie.Points K C.G) := originKernelGeometricTopology C.G
  have _ : IsTopologicalGroup (GeometricLie.Points K C.G) :=
    originKernelGeometricTopologicalGroup C.G
  have h1 := continuous_geometricPoint C.G
  have h2 := continuous_sectionsEquiv C.G
  have h3 : Continuous fun z : rationalPoints C.G => g * geometricPoint C.G z * g⁻¹ :=
    (continuous_const.mul h1).mul continuous_const
  exact (h2.comp h3).congr fun z => rfl

variable {C : Chart R P} {S : SplitChart R k} (M : C.OriginModel S)

/-- A point of the full fixer whose conjugate is the generic point of an integral
section with trivial reduction has trivial reduction. -/
theorem fixerReduction_eq_one {v : ToralPoint D ℚ}
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hle : C.fixer v ≤ M.integral h)
    (g : C.fixer v) (s : M.model.integralSections)
    (hs : M.model.integralPointMap s = Chart.OriginModel.conjugate (C.point h) g.val)
    (h1 : M.model.reduction s = 1) :
    M.fixerReduction h hle g = 1 := by
  have he : (MonoidHom.ofInjective M.model.integralPointMap_injective).symm
      ⟨Chart.OriginModel.conjugate (C.point h) g.val, hle g.2⟩ = s := by
    rw [MulEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [MonoidHom.ofInjective_apply]
    exact hs.symm
  change M.special (M.model.reduction ((MonoidHom.ofInjective
    M.model.integralPointMap_injective).symm
      ⟨Chart.OriginModel.conjugate (C.point h) g.val, hle g.2⟩)) = 1
  rw [he, h1, map_one]

set_option maxHeartbeats 400000 in
/-- **The kernel of the reduction is open.** The points of the full fixer of `v`
whose reduction through the integral model at the origin is trivial form an open
subset of the rational points. -/
theorem isOpen_ker_fixerReduction {v : ToralPoint D ℚ}
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hle : C.fixer v ≤ M.integral h) :
    @IsOpen (rationalPoints C.G) (rationalPointTopology F C.G.X)
      ((M.fixerReduction h hle).ker.map (C.fixer v).subtype : Set (rationalPoints C.G)) := by
  classical
  have : IsAffine M.model.group.X.left := isAffine_of_isAffineHom M.model.group.X.hom
  let _ : TopologicalSpace (rationalPoints C.G) := rationalPointTopology F C.G.X
  let _ : TopologicalSpace (rationalPoints (extG C.G)) := rationalPointTopology K (extG C.G).X
  have _ : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  obtain ⟨T, hT⟩ := (inferInstance : Algebra.FiniteType (sepClosureIntegers F)
    (AffineCoordinateRing (sepClosureIntegers F) M.model.group.X)).out
  let c : rationalPoints C.G → AffineCoordinateRing (sepClosureIntegers F) M.model.group.X → K :=
    fun g a => M.model.coordinateAlgHom (Chart.OriginModel.conjugate (C.point h) g) a
  have hc : ∀ a, Continuous fun g => c g a := fun a =>
    (M.model.continuous_coordinateAlgHom_apply_generic a).comp
      (continuous_conjugate C (C.point h))
  let U : Set (rationalPoints C.G) := ⋂ a ∈ T, {g | ‖c g a - c 1 a‖ < 1}
  have hU : IsOpen U := isOpen_biInter_finset fun a _ =>
    isOpen_lt (continuous_norm.comp ((hc a).sub continuous_const)) continuous_const
  have h1U : (1 : rationalPoints C.G) ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, norm_zero]
    exact fun _ _ => zero_lt_one
  have hsub : U ∩ (C.fixer v : Set (rationalPoints C.G)) ⊆
      ((M.fixerReduction h hle).ker.map (C.fixer v).subtype : Set (rationalPoints C.G)) := by
    rintro g ⟨hgU, hgv⟩
    obtain ⟨s, hs⟩ := hle hgv
    refine ⟨⟨g, hgv⟩, ?_, rfl⟩
    refine fixerReduction_eq_one M hle ⟨g, hgv⟩ s hs ?_
    have hk : s ∈ M.model.congruenceKernelAt 1 := by
      rw [IntegralModel.mem_congruenceKernelAt, ← map_one (M.model.reductionAt 1),
        M.model.reductionAt_eq_iff_of_adjoin_eq_top hT]
      intro a ha
      rw [PNat.one_coe, pow_one]
      apply mem_maximalIdeal_of_norm_lt_one
      have hga : ‖c g a - c 1 a‖ < 1 := by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hgU
        exact hgU a ha
      have hcg : c g a = algebraMap (sepClosureIntegers F) K
          (M.model.integralCoordinateAlgHom s a) := by
        have e := coordinateAlgHom_integralPointMap M.model s a
        rw [hs] at e
        exact e
      have hc1 : c 1 a = algebraMap (sepClosureIntegers F) K
          (M.model.integralCoordinateAlgHom 1 a) := by
        have e := coordinateAlgHom_integralPointMap M.model 1 a
        rw [map_one] at e
        rw [← e]
        show M.model.coordinateAlgHom (Chart.OriginModel.conjugate (C.point h) 1) a = _
        rw [map_one]
      rw [hcg, hc1, ← map_sub] at hga
      exact hga
    rw [IntegralModel.congruenceKernelAt_one] at hk
    exact hk
  have hN : U ∩ (C.fixer v : Set (rationalPoints C.G)) ∈ 𝓝 (1 : rationalPoints C.G) :=
    (hU.inter (FixerTopology.isOpen_fixer C v)).mem_nhds ⟨h1U, (C.fixer v).one_mem⟩
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset hN hsub)

end Chart

end OriginKernel

open OriginKernel in
/-- **The kernel of the reduction is open.** -/
theorem originKernelOpen : OriginKernelOpenStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C S M v h hle _
  exact isOpen_ker_fixerReduction M hle

end Langlands.Endoscopy.Weighted.Facet
