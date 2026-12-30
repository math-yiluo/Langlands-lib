import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSplitCentralUniformizerCover
import Langlands.BruhatTits.SpecialCompact.JointBasisProof
import Langlands.Endoscopy.LieKernel.CartanCompactnessProof
import Langlands.Endoscopy.LieKernel.RegularAe
import Langlands.Endoscopy.Weighted.ToralOrbitClosed
import Langlands.GroupScheme.Rational.MaximalTorusFiniteType
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.Representation.Aubert.General.StandardFamilyStructure
import Langlands.GroupScheme.Rational.SplitComponentProof

/-! # Regular directions for overlaps under the adjoint action -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.AdjointOverlap

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory Filter _root_.Topology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily Langlands.QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances Pointwise

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The lowest coefficient of the characteristic polynomial of `ad` which is
not identically zero. -/
def coeff (x : Space G) : F :=
  (LieAlgebra.ad F (Space G) x).charpoly.coeff (RegularGeneric.adMinTrailingDegree F (Space G))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem coeff_smul (g : rationalPoints G) (v : Space G) : coeff (g • v) = coeff v := by
  unfold coeff
  rw [CartanCompact.charpoly_ad_smul]

set_option maxHeartbeats 1200000 in
/-- A maximal split torus fixes a direction on which the coefficient does not vanish. -/
theorem exists_fixed (hG : IsConnectedReductive G) (dx : Measure (Space G)) [dx.IsAddHaarMeasure]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (i : S.toGrp ⟶ G) (hi : IsMaximalSplitTorus i) :
    ∃ x : Space G, coeff x ≠ 0 ∧ ∀ s : rationalPoints S.toGrp, rationalPoints.map i s • x = x := by
  obtain ⟨T, j, hj, f, hf⟩ := exists_maximalTorus_extension_of_finiteType G i hi.1.1.isTorus hi.1.2
  have : IsAffineHom T.X.hom := hj.2.1.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨y, hy⟩ := RegularGeneric.exists_maxGenEigenspace_eq_range hG j hj
  have hN := adjointSlice_nhds_one G y _ (CartanCompact.self_mem_fittingZero F y)
    (CartanCompact.sup_range_eq_top F y) univ_mem univ_mem
  have hd : Dense {x : Space G | coeff x ≠ 0} := Measure.dense_of_ae
    (RegularGeneric.ae_coeff_adMinTrailingDegree_ne_zero dx)
  obtain ⟨w, ⟨g, -, v, hv, -, rfl⟩, hw⟩ := mem_closure_iff_nhds.1 (hd y) _ hN
  refine ⟨v, by simpa only [Set.mem_ofPred_eq, coeff_smul] using hw, ?_⟩
  rw [CartanCompact.fittingZero, hy] at hv
  obtain ⟨u, rfl⟩ := hv
  intro s
  rw [← hf, rationalPoints_map_comp_apply]
  let t := rationalPoints.map f s
  change GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G (rationalPoints.map j t))
    (Lie.targetMapLinear j F u) = _
  rw [AffineWeil.sectionsCoeffEquiv_target, ← lieKernelHomLinear_adjoint]
  congr 1
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val, mul_comm (Lie.constant _ _), mul_inv_cancel_right]

set_option maxHeartbeats 1600000 in
/-- A compact set of good directions that meets every one of its translates. -/
theorem exists_directions (hG : IsConnectedReductive G) (dx : Measure (Space G)) [dx.IsAddHaarMeasure] :
    ∃ C : Set (Space G), IsCompact C ∧ (∀ z ∈ C, coeff z ≠ 0) ∧
      ∀ g : rationalPoints G, ∃ z ∈ C, g • z ∈ C := by
  obtain ⟨S, i, ν, hi, hν⟩ := exists_maximalSplitTorus_genericCocharacter hG
  obtain ⟨x, hx, hfix⟩ := exists_fixed hG dx i hi
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F G hG).1
  obtain ⟨H, hH, Y, hY, hcover⟩ :=
    HarishChandraSchwartz.rationalSplitCentralUniformizerCover_of_jointSpecialCompactBasis
      BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence hG hi hν ha
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  let C := (fun l : rationalPoints G => l⁻¹ • x) '' Y ∪
    (fun k : rationalPoints G => k • x) '' (H : Set (rationalPoints G))
  refine ⟨C, (hY.image (continuous_inv.smul continuous_const)).union
    (hH.image (continuous_id.smul continuous_const)), ?_, ?_⟩
  · rintro _ (⟨l, -, rfl⟩ | ⟨k, -, rfl⟩) <;> rwa [coeff_smul]
  intro g
  obtain ⟨m, -, -, b, ⟨p, ⟨k, hk, w, hw, rfl⟩, l, hl, rfl⟩, he⟩ :=
    hcover (leftQuotientMap (rationalPoints.map a).range g)
  rw [Set.mem_singleton_iff] at hw
  subst w
  rw [leftQuotientMap_apply, leftQuotientMap_apply, Quotient.eq, QuotientGroup.rightRel_apply] at he
  obtain ⟨z, hz⟩ := he
  have hz' : ∀ v : Space G, rationalPoints.map a z • v = v := by
    intro v
    change GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G (rationalPoints.map a z)) v = v
    rw [AffineWeil.sectionsCoeffEquiv_target]
    exact ha.1.2.adjoint_eq a _ _
  have hm : uniformizerPowers i (.ofAdd m) • x = x := hfix _
  refine ⟨l⁻¹ • x, .inl ⟨l, hl, rfl⟩, .inr ⟨k, hk, ?_⟩⟩
  rw [← eq_mul_inv_iff_mul_eq.mp hz, mul_smul, hz', mul_smul, smul_inv_smul, mul_smul, hm]

end Langlands.Endoscopy.LieKernel.AdjointOverlap
