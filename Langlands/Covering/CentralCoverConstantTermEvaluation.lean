import Langlands.Covering.CentralCoverLocalFinitenessStatement
import Langlands.Covering.CentralCoverUniformGrowthFrechetInstances
import Langlands.Global.AdelicLeviFiniteVolume
import Langlands.Global.AdelicRepresentationHeightPropernessProof

/-! # Evaluation of covering constant terms

On the uniform moderate growth space, averaging over a compact rational quotient
and evaluating at a point of the covering is continuous linear. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : H ⟶ G)

local notation "U" => SubgroupFunctor.range j
local notation "A" => AdelicSubgroupPoints.adelicPoints F G U
local notation "Γ" => AdelicSubgroupPoints.rationalSubgroup F G U

/-- The left-invariant integrand for a lifted subgroup descends to its rational quotient. -/
def coverConstantTermIntegrand {jH : A →* E} (hjH : IsUnipotentLift π σ A jH)
    {φ : E → ℂ} (hφ : IsLeftInvariantUnder σ.range φ) (e : E) :
    AdelicSubgroupPoints.RationalQuotient F G U → ℂ := by
  refine LeftCosetSpace.lift Γ (fun n => φ (jH n * e)) ?_
  intro delta n
  have hr : ((delta : A) : AdelicGroupPoints F G) ∈ AdelicGroupPoints.rationalSubgroup F G := by
    obtain ⟨q, hq⟩ := delta.property
    exact ⟨q.val, congrArg Subtype.val hq⟩
  change φ (jH ((delta : A) * n) * e) = φ (jH n * e)
  calc
    _ = φ ((jH (delta : A) * jH n) * e) :=
      congrArg (fun x : E => φ (x * e)) (jH.map_mul _ _)
    _ = φ (jH (delta : A) * (jH n * e)) := congrArg φ (mul_assoc _ _ _)
    _ = φ (σ ⟨_, hr⟩ * (jH n * e)) :=
      congrArg (fun x : E => φ (x * (jH n * e))) (hjH.rational (delta : A) hr)
    _ = _ := hφ _ ⟨_, rfl⟩ _

omit [IsAffine G.X.left] in
theorem continuous_coverConstantTermIntegrand [IsTopologicalGroup E]
    {jH : A →* E} (hjH : IsUnipotentLift π σ A jH) {φ : E → ℂ}
    (hφ : IsLeftInvariantUnder σ.range φ) (hc : Continuous φ) (e : E) :
    Continuous (coverConstantTermIntegrand j hjH hφ e) :=
  (LeftCosetSpace.continuous_iff Γ).mpr (hc.comp (hjH.continuous.mul continuous_const))

variable {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (R : ℝ) (L : Subgroup E)

local notation "𝔉" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "weight" => fun e : E => RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R

omit [IsAffine G.X.left] in
include hN in
private theorem continuous_weight (hπ : Continuous π) : Continuous weight := by
  let scale : ℝ := (N : ℝ) ^ (∑ w : NumberField.InfinitePlace F, w.mult)
  have hscale : scale ≠ 0 := (pow_pos (by exact_mod_cast hN) _).ne'
  have hSource (x : AdelicGroupPoints F G) :
      RepresentationGrowth.adelicSourceNorm F G rho x =
        RepresentationGrowth.adelicHeight F G rho x / scale := by
    rw [RepresentationGrowth.adelicHeight_eq_scalar_mul_sourceNorm]
    exact (mul_div_cancel_left₀ _ hscale).symm
  simp only [hSource]
  refine (((RepresentationGrowth.continuous_adelicHeight F G rho hN).comp hπ).div_const
    scale).rpow_const (fun x => Or.inl ?_)
  change RepresentationGrowth.adelicHeight F G rho (π x) / scale ≠ 0
  rw [← hSource]
  exact (RepresentationGrowth.adelicSourceNorm_pos F G rho hN _).ne'

variable [IsTopologicalGroup E] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [IsClosedImmersion j.hom.hom.left]

/-- Averaging over the compact rational quotient of a lifted subgroup and evaluating at
a point of the covering gives a continuous complex-linear form. -/
def UniformGrowthFrechetSpace.constantTermEvaluation
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G U)]
    {jH : A →* E} (hπ : IsCoveringMap π)
    (hjH : IsUnipotentLift π σ A jH) (e : E) : 𝔉 →L[ℂ] ℂ := by
  let : IsClosed (A : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : LocallyCompactSpace A := this.locallyCompactSpace
  let : BorelSpace (AdelicSubgroupPoints.RationalQuotient F G U) :=
    AdelicSubgroupPoints.rationalQuotientBorelSpace F G U
  let measure := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G U
  let : IsProbabilityMeasure measure :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U
  let φ := UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
  have hf (f : 𝔉) : IsLeftInvariantUnder σ.range (φ f) ∧ Continuous (φ f) :=
    ⟨f.property.1, f.property.2.1⟩
  let integrand (f : 𝔉) := coverConstantTermIntegrand j hjH (hf f).1 e
  have hvalue (f : 𝔉) :
      coverSubgroupConstantTerm j jH (φ f) e = ∫ q, integrand f q ∂measure := by
    change (∫ q, φ f (jH (Quotient.out q) * e) ∂measure) = _
    congr 1
    funext q
    exact congrArg (integrand f) (Quotient.out_eq q : LeftCosetSpace.mk Γ (Quotient.out q) = q)
  have hIntegrable (f : 𝔉) : Integrable (integrand f) measure := by
    have hc : Continuous (integrand f) :=
      continuous_coverConstantTermIntegrand j hjH (hf f).1 (hf f).2 e
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let operator : 𝔉 →ₗ[ℂ] ℂ :=
    { toFun := fun f => coverSubgroupConstantTerm j jH (φ f) e
      map_add' := by
        intro f g
        rw [hvalue, hvalue, hvalue, ← integral_add (hIntegrable f) (hIntegrable g)]
        congr 1
        funext q
        induction q using Quotient.inductionOn
        rfl
      map_smul' := by
        intro c f
        rw [hvalue, hvalue, RingHom.id_apply, ← integral_smul]
        congr 1
        funext q
        induction q using Quotient.inductionOn
        rfl }
  let D := weightedDerivativeCLM hsmooth hcalc rho π σ hN hrho R L hπ 1
  have hweight (x : E) : 0 < weight x :=
    Real.rpow_pos_of_pos (RepresentationGrowth.adelicSourceNorm_pos F G rho hN (π x)) R
  have hpoint (f : 𝔉) (x : E) : ‖φ f x‖ ≤ weight x * ‖D f‖ := by
    change ‖UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f x‖ ≤ _
    rw [toFun_apply_eq_weight_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hweight x)]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero (D f) x)
      (hweight x).le
  refine { operator with cont := ?_ }
  obtain ⟨C, hC, hcover⟩ := LeftCosetSpace.exists_isCompact_cover Γ
  have hc : Continuous (fun n : A => weight (jH n * e)) :=
    (continuous_weight rho hN R hπ.continuous).comp (hjH.continuous.mul continuous_const)
  obtain ⟨b, hb⟩ := (hC.image hc).bddAbove
  let B := max b 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hnorm (f : 𝔉) : ‖operator f‖ ≤ B * ‖D f‖ := by
    change ‖coverSubgroupConstantTerm j jH (φ f) e‖ ≤ _
    rw [hvalue]
    have hdom : ∀ᵐ q ∂measure, ‖integrand f q‖ ≤ B * ‖D f‖ :=
      Eventually.of_forall (by
        intro q
        obtain ⟨n, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
        obtain ⟨delta, hdelta, hn⟩ := hcover n
        rw [← LeftCosetSpace.mk_subgroup_mul Γ ⟨delta, hdelta⟩ n]
        change ‖φ f (jH (delta * n) * e)‖ ≤ _
        exact (hpoint f _).trans (mul_le_mul_of_nonneg_right
          ((hb ⟨delta * n, hn, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)))
    exact (norm_integral_le_of_norm_le_const hdom).trans_eq (by simp [Measure.real_def])
  apply continuous_iff_continuousAt.mpr
  intro f
  change Tendsto operator (𝓝 f) (𝓝 (operator f))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnear : ∀ᶠ g in 𝓝 f, dist (D g) (D f) < ε / B :=
    Metric.tendsto_nhds.mp D.continuous.continuousAt _ (div_pos hε hB)
  filter_upwards [hnear] with g hg
  rw [dist_eq_norm, ← map_sub] at hg ⊢
  calc
    ‖operator (g - f)‖ ≤ B * ‖D (g - f)‖ := hnorm _
    _ < B * (ε / B) := mul_lt_mul_of_pos_left hg hB
    _ = ε := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hB.ne']

@[simp] theorem UniformGrowthFrechetSpace.constantTermEvaluation_apply
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G U)]
    {jH : A →* E} (hπ : IsCoveringMap π)
    (hjH : IsUnipotentLift π σ A jH) (e : E) (f : 𝔉) :
    constantTermEvaluation j hsmooth hcalc rho hN hrho R L hπ hjH e f =
      coverSubgroupConstantTerm j jH
        (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f) e :=
  rfl

end Langlands.Covering.CentralCover
