import Langlands.Representation.RealReductive.CartanCoverExponential
import Langlands.Representation.RealReductive.CompactPolarConjugators
import Langlands.Representation.RealReductive.ConjugationAverageSchwartz
import Langlands.Representation.RealReductive.EllipticCartanPolarFixed
import Langlands.Representation.RealReductive.EllipticCartanPhase
import Langlands.Analysis.CompactManifoldVectorIntegral

/-! # Local smoothness of orbital integrals of compact tests -/

set_option autoImplicit false
noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter Langlands.QuotientIntegration
  Langlands.LinearLieGroup
open scoped Manifold ContDiff Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open private zeroToUnits zeroExpStructure zeroRangeEquiv contMDiff_comp_zeroRangeEquiv_symm
  from Langlands.Representation.RealReductive.Schwartz

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)} {f : R.zeroGroup → ℂ}

private theorem smooth_setIntegral_conj (hf : R.IsSmoothOnZeroGroup f)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {T : Set R.zeroGroup} (hT : IsCompact T) :
    R.IsSmoothOnZeroGroup (fun y => ∫ x in T, f (x⁻¹ * y * x) ∂μ) := by
  have : T2Space G := R.t2Space
  let := (zeroExpStructure R).chartedSpace
  let := (zeroExpStructure R).lieGroup ∞
  let := isCompact_iff_compactSpace.mp hT
  let η := μ.comap (Subtype.val : T → R.zeroGroup)
  have : IsFiniteMeasure η := by
    constructor
    rw [show η = _ from rfl, Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ => MeasurableSet.subtype_image hT.isClosed.measurableSet) _ MeasurableSet.univ]
    simpa using hT.measure_lt_top (μ := μ)
  let j : C(T, (zeroToUnits R).range) :=
    ⟨fun x => zeroRangeEquiv R x, (zeroRangeEquiv R).continuous.comp continuous_subtype_val⟩
  let F (p : (zeroToUnits R).range × (zeroToUnits R).range) :=
    f ((zeroRangeEquiv R).symm (p.2⁻¹ * p.1 * p.2))
  let I := 𝓘(ℝ, R.zeroGroupLieAlgebra)
  have hF : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ F :=
    (contMDiff_comp_zeroRangeEquiv_symm R hf).comp
      ((contMDiff_snd.inv.mul contMDiff_fst).mul contMDiff_snd)
  have hs := Langlands.Analysis.CompactManifoldVectorIntegral.contMDiff_weightedIntegral
    η (1 : C(T, ℂ)) j hF
  have hu := isSmoothOnZeroGroup_of_contMDiff_range R hs
  have he (y : R.zeroGroup) := integral_subtype_comap (μ := μ) hT.isClosed.measurableSet
    (fun x : R.zeroGroup => f (x⁻¹ * y * x))
  simpa only [Function.comp_def, ContinuousMap.one_apply, one_smul, F, j, ContinuousMap.coe_mk,
    map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply, η,
    he] using hu

private theorem orbital_eq_setIntegral (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) [CompactSpace (R.cartanSubgroup h)]
    {μ : Measure R.zeroGroup} {μH : Measure (R.cartanSubgroup h)} [μH.IsHaarMeasure]
    [IsMulRightInvariant μH] {ν : Measure (LeftQuotient (R.cartanSubgroup h))}
    (hν : IsCompatible (R.cartanSubgroup h) μ μH ν) (hf : Continuous f)
    (b : R.cartanSubgroup h) {T : Set R.zeroGroup} (hT : IsCompact T)
    (ht : Function.support (fun x : R.zeroGroup => f (x⁻¹ * b.val * x)) ⊆ T) :
    cartanOrbitalIntegral h ν b f =
      (μH.real univ)⁻¹ • ∫ x in T, f (x⁻¹ * b.val * x) ∂μ := by
  have : T2Space G := R.t2Space
  let F (x : R.zeroGroup) := f (x⁻¹ * b.val * x)
  have hc : R.cartanSubgroup h ≤ Subgroup.centralizer {b.val} :=
    fun _ hz => Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR hh hz b.2).eq
  have hav : quotientAverage (R.cartanSubgroup h) μH F = fun q =>
      μH.real univ • centralizingOrbitFunction (R.cartanSubgroup h) b.val f q := by
    funext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rw [quotientAverage_mk, centralizingOrbitFunction_mk hc]
    simp only [F, conj_left_mul_of_mem_centralizer hc, integral_const]
  have hcs : HasCompactSupport F := hT.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ht hT.isClosed)
  have hm : μH.real univ ≠ 0 := (measureReal_univ_pos (μ := μH)).ne'
  have hi := hν.integral_formula F (hf.comp ((continuous_id.inv.mul continuous_const).mul continuous_id)) hcs
  rw [hav, integral_smul] at hi
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => Classical.byContradiction fun hn => hx (ht hn)), ← hi, inv_smul_smul₀ hm]
  rfl

open private continuous_cartanZeroExpToSubgroup from
  Langlands.Representation.RealReductive.CartanSubgroupExponential
open private cartanZeroExpToSubgroup_zero from
  Langlands.Representation.RealReductive.CartanCoverExponential

/-- The unweighted orbital integral of a smooth compact test is smooth on the
elliptic Cartan wherever all positive noncompact imaginary roots avoid one. -/
theorem contDiffAt_cartanOrbitalIntegral_compact (hR : R.IsConnectedRealPoints)
    (hI : R.IsInnerType) (hh : R.IsEllipticCartan h) (hP : R.IsCartanPositiveSystem h P)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {μH : Measure (R.cartanSubgroup h)} [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    {ν : Measure (LeftQuotient (R.cartanSubgroup h))}
    (hν : IsCompatible (R.cartanSubgroup h) μ μH ν) (hf : R.IsSmoothOnZeroGroup f)
    (hs : HasCompactSupport f) (b : R.cartanSubgroup h)
    (hb : ∀ α ∈ P, R.IsNoncompactImaginaryCartanRoot h α →
      (R.cartanRootCharacter h α b : ℂ) ≠ 1) :
    ContDiffAt ℝ ∞ (fun Y => cartanOrbitalIntegral h ν (b.val * R.cartanZeroExp h Y) f) 0 := by
  have : CompactSpace (R.cartanSubgroup h) := R.compactSpace_cartanSubgroup_of_isEllipticCartan hI hh
  have hk : (b : G) ∈ R.maximalCompact := by
    have hle := (cartanSubgroup_eq_cartanCompactPart_of_isEllipticCartan hI hh).le
    exact (hle b.property).2
  obtain ⟨T, hT, ht⟩ := R.exists_isCompact_conjugators hk
    (fun _ => eq_zero_of_fixed_ellipticCartan hI hh hP b hb)
    (hs.image (continuous_subtype_val : Continuous (Subtype.val : R.zeroGroup → G)))
  let L : R.cartanZeroLieAlgebra h →ₗ[ℝ] R.zeroGroupLieAlgebra := Submodule.inclusion inf_le_right
  have hL : ContDiffAt ℝ ∞ L 0 := L.toContinuousLinearMap.contDiff.contDiffAt
  have hu := smooth_setIntegral_conj hf μ hT b.val
  have hv := (show ContDiffAt ℝ ∞ (fun X => ∫ x in T,
      f (x⁻¹ * (b.val * R.zeroGroupExp X) * x) ∂μ) (L 0) by rw [map_zero]; exact hu).comp 0 hL
  refine (hv.const_smul (μH.real univ)⁻¹).congr_of_eventuallyEq ?_
  let B (Y : R.cartanZeroLieAlgebra h) := b * R.cartanZeroExpToSubgroup hR hh.1.1 Y
  have hc : Continuous B := continuous_const.mul (continuous_cartanZeroExpToSubgroup R hR hh.1.1)
  have he : Tendsto (fun Y => (B Y : G)) (𝓝 0) (𝓝 (b : G)) := by
    have he' : Continuous (fun Y => (B Y : G)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp hc)
    simpa only [B, cartanZeroExpToSubgroup_zero hR hh.1.1, mul_one] using he'.tendsto 0
  filter_upwards [he.eventually ht] with Y hY
  apply orbital_eq_setIntegral hR hh.1.1 hν hf.continuous (B Y) hT
  intro x hx
  exact hY x ⟨x⁻¹ * (B Y).val * x, subset_tsupport f hx, rfl⟩

end Langlands.RealReductive.RealReductiveGroup
