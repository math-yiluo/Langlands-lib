import Langlands.Representation.Archimedean.CoverJacquetFrobeniusAdjoint
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # The translated Frobenius coefficient on a finite central cover -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Filter Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Multiplicative Set
open scoped ContDiff Manifold InnerProductSpace TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "D" => R.coverCompactFiniteLieAction p hp π
local notation "W" => (inducedFamilyKFinite p P d.inducing.action : Type _)
local notation "A" => d.frobeniusAdjoint ν μ hP
local notation "J" => d.frobeniusSectionAt ν μ hP d.normalizedExponent

private theorem continuous_frobeniusIntegrand (w : W) (v : V) :
    Continuous (fun x : E × K => ⟪w.val x.2, (J v).val (x.1⁻¹ * (x.2 : E))⟫_ℂ) := by
  have hw : Continuous (fun k : K => w.val k) := by
    obtain ⟨F, hF⟩ := w.val.property
    change Continuous (w.val.val : K → d.inducing.Space)
    rw [← hF]
    exact ((sectionRightWord_spec p P d.inducing.action F).1 []).comp continuous_subtype_val
  have hJ : Continuous (J v).val := (sectionRightWord_spec p P d.inducing.action (J v)).1 []
  exact (hw.comp continuous_snd).inner
    (hJ.comp (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)))

/-- The translated compact Frobenius pairing minus the Hilbert coefficient of
the compact-finite adjoint, as a complex-linear function of the test vector. -/
def frobeniusCoefficientDifference (w : W) (g : E) : V →ₗ[ℂ] ℂ where
  toFun v := (∫ k : K, ⟪w.val k, (J v).val (g⁻¹ * (k : E))⟫_ℂ ∂ν) -
    ⟪j (A w), π.action g (j v)⟫_ℂ
  map_add' u v := by
    let : T2Space G := R.t2Space
    let : T2Space E := hp.t2Space
    let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
    have h (z : V) : Integrable (fun k : K => ⟪w.val k, (J z).val (g⁻¹ * (k : E))⟫_ℂ) ν :=
      ((d.continuous_frobeniusIntegrand ν μ hP w z).comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp only [map_add, Submodule.coe_add, Pi.add_apply, inner_add_right]
    rw [integral_add (h u) (h v), add_sub_add_comm]
  map_smul' c v := by
    simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, inner_smul_right,
      RingHom.id_apply, smul_eq_mul, mul_sub]
    rw [integral_const_mul]

theorem frobeniusCoefficientDifference_apply (w : W) (g : E) (v : V) :
    d.frobeniusCoefficientDifference ν μ hP w g v =
      (∫ k : K, ⟪w.val k, (J v).val (g⁻¹ * (k : E))⟫_ℂ ∂ν) -
        ⟪j (A w), π.action g (j v)⟫_ℂ := rfl

/-- The coefficient difference is continuous in the translating element. -/
theorem continuous_frobeniusCoefficientDifference (w : W) (v : V) :
    Continuous (fun g : E => d.frobeniusCoefficientDifference ν μ hP w g v) := by
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space E := hp.t2Space
  let : LocallyCompactSpace E := hp.locallyCompactSpace
  let : SecondCountableTopology E := hp.secondCountableTopology
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  simp only [frobeniusCoefficientDifference_apply]
  refine Continuous.sub ?_ (continuous_const.inner
    (π.continuous_action.comp (continuous_id.prodMk continuous_const)))
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := ν) (s := Set.univ)
      (d.continuous_frobeniusIntegrand ν μ hP w v) isCompact_univ)

/-- Compact equivariance of the Frobenius embedding gives equality of the
two translated coefficients on the lifted maximal compact. -/
theorem frobeniusCoefficientDifference_compact (w : W) (v : V) (a : K) :
    d.frobeniusCoefficientDifference ν μ hP w (a : E) v = 0 := by
  let s := R.coverCompactFiniteKAction p hp π
  rw [frobeniusCoefficientDifference_apply, sub_eq_zero]
  change (∫ k : K, ⟪w.val k, (J v).val ((a : E)⁻¹ * (k : E))⟫_ℂ ∂ν) =
    ⟪j (A w), j (s a v)⟫_ℂ
  rw [d.inner_frobeniusAdjoint]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  change ⟪w.val k, (J v).val ((a : E)⁻¹ * (k : E))⟫_ℂ =
    ⟪w.val k, (d.frobeniusCompactFinite ν μ hP (s a v)).val k⟫_ℂ
  rw [d.frobeniusSectionAt_translate, d.frobeniusSectionAt_compact,
    d.frobeniusCompactFinite_apply]

set_option maxHeartbeats 750000 in
/-- Right translation along a lifted exponential differentiates the
coefficient difference by the infinitesimal action on the test vector. -/
theorem hasDerivAt_frobeniusCoefficientDifference (w : W) (v : V) (X : R.lieAlgebra) (g : E) :
    HasDerivAt (fun t : ℝ => d.frobeniusCoefficientDifference ν μ hP w
      (g * R.coverExp p (t • X)) v)
      (d.frobeniusCoefficientDifference ν μ hP w g (D (1 ⊗ₜ[ℝ] X) v)) 0 := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let γ (t : ℝ) := R.coverExp p (t • X)
  have hγ : Continuous γ := (R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)
  let dv := D (1 ⊗ₜ[ℝ] X) v
  let f (z : V) (x : E) (k : K) := ⟪w.val k, (J z).val (x⁻¹ * (k : E))⟫_ℂ
  have hf (z : V) : Continuous (uncurry (f z)) := d.continuous_frobeniusIntegrand ν μ hP w z
  have hd₀ (x : E) (k : K) : HasDerivAt (fun t => f v (x * γ t) k) (f dv x k) 0 := by
    simpa only [f, γ, mul_inv_rev, mul_assoc, inner_zero_left, add_zero] using
      (hasDerivAt_const (0 : ℝ) (w.val k)).inner ℂ
        (d.hasDerivAt_frobeniusSection ν μ hP v X (x⁻¹ * (k : E)))
  have hadd (t u : ℝ) : γ (t + u) = γ t * γ u := by
    simp only [γ, ← R.coverOneParameter_apply p hp X]
    exact (R.coverOneParameter p X).map_mul (ofAdd t) (ofAdd u)
  have hd (t : ℝ) (k : K) :
      HasDerivAt (fun u => f v (g * γ u) k) (f dv (g * γ t) k) t := by
    have h := hd₀ (g * γ t) k
    rw [← sub_self t] at h
    have he (u : ℝ) : γ t * γ (u - t) = γ u := by
      rw [← hadd, add_comm t, sub_add_cancel]
    simpa only [comp_def, mul_assoc, he] using h.comp_sub_const t t
  have hcont (z : V) : Continuous (uncurry (fun t k => f z (g * γ t) k)) :=
    (hf z).comp ((continuous_const.mul (hγ.comp continuous_fst)).prodMk continuous_snd)
  have hslice (z : V) (t : ℝ) : Continuous (fun k => f z (g * γ t) k) :=
    (hcont z).comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_univ (X := K))).exists_bound_of_continuousOn
      (hcont dv).continuousOn
  have hI : HasDerivAt (fun t => ∫ k, f v (g * γ t) k ∂ν)
      (∫ k, f dv (g * γ 0) k ∂ν) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds 0 one_pos)
      (Eventually.of_forall fun t => (hslice v t).aestronglyMeasurable)
      ((hslice v 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hslice dv 0).aestronglyMeasurable
      (Eventually.of_forall fun k t ht => hB (t, k) ⟨ht, mem_univ _⟩)
      (integrable_const B)
      (Eventually.of_forall fun k t _ => hd t k)).2
  let := R.coverChartedSpace p hp
  have hπ := R.hasDerivAt_coverExp_orbit p hp π.action (j v) X 0 v.val.property
  simp only [zero_smul, R.coverExp_zero p hp, map_one, one_apply_eq_self,
    ← R.coverCompactFiniteLieAction_real p hp π] at hπ
  have hg := ((π.action g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hπ
  have hH := (hasDerivAt_const (0 : ℝ) (j (A w))).inner ℂ hg
  simpa only [frobeniusCoefficientDifference_apply, f, γ, dv, zero_smul, R.coverExp_zero p hp,
    mul_one, ContinuousLinearMap.coe_restrictScalars', inner_zero_left, add_zero, map_mul,
    mul_apply_eq_comp, comp_def] using hI.fun_sub hH

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
