import Langlands.Analysis.Meromorphic.PiOperatorAssembly
import Langlands.Covering.CentralCoverConstantTermEvaluation
import Langlands.Covering.CentralCoverRightConvolutionDifferentiation
import Langlands.Covering.CentralCoverUniformGrowthEvaluation

/-! # Scalar analytic equations for the covering system -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj ENNReal Manifold

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  (σ : rationalSubgroup F G →* E)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (R : ℝ) (L : Subgroup E)

local notation "𝔉" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "value" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
local notation "eval" => UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Evaluation at a fixed point after convolution by a continuous compactly supported kernel
is a continuous complex-linear form on the covering growth space. -/
def UniformGrowthFrechetSpace.convolutionEvaluation
    {h : E → ℂ} (hh : Continuous h) (hc : HasCompactSupport h) (x : E) : 𝔉 →L[ℂ] ℂ := by
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let := UniformGrowthFrechetSpace.isTopologicalAddGroup hsmooth hcalc rho π σ hN hrho R L
    hπ.isCoveringMap
  let measure := coverHaarMeasure hπ
  let integrand (f : 𝔉) (g : E) := h g * value f (x * g)
  have hint (f : 𝔉) : Integrable (integrand f) measure :=
    coverRightConvolution_integrable hπ hh hc f.property.2.1.locallyIntegrable x
  let A : 𝔉 →ₗ[ℂ] ℂ :=
    { toFun := fun f => coverRightConvolution hπ h (value f) x
      map_add' := by
        intro f g
        change (∫ y, h y * (value f (x * y) + value g (x * y)) ∂measure) =
          (∫ y, integrand f y ∂measure) + (∫ y, integrand g y ∂measure)
        simp only [mul_add]
        exact integral_add (hint f) (hint g)
      map_smul' := by
        intro c f
        change (∫ y, h y * (c * value f (x * y)) ∂measure) = c * (∫ y, integrand f y ∂measure)
        simp only [mul_left_comm (h _) c, ← integral_const_mul, integrand] }
  let weight := growthWeight rho π R
  have hpos (e : E) : 0 < weight e := growthWeight_pos rho π hN R e
  have hweight : Continuous weight := by
    let scale : ℝ := (N : ℝ) ^ (∑ w : NumberField.InfinitePlace F, w.mult)
    have hscale : scale ≠ 0 := (pow_pos (by exact_mod_cast hN) _).ne'
    have hSource (g : AdelicGroupPoints F G) :
        adelicSourceNorm F G rho g = adelicHeight F G rho g / scale := by
      rw [adelicHeight_eq_scalar_mul_sourceNorm]
      exact (mul_div_cancel_left₀ _ hscale).symm
    change Continuous (fun e : E => adelicSourceNorm F G rho (π e) ^ R)
    simp only [hSource]
    refine (((continuous_adelicHeight F G rho hN).comp hπ.isCoveringMap.continuous).div_const
      scale).rpow_const (fun e => Or.inl ?_)
    change adelicHeight F G rho (π e) / scale ≠ 0
    rw [← hSource]
    exact (adelicSourceNorm_pos F G rho hN _).ne'
  let derivative := weightedOneCLM hsmooth hcalc rho π σ hN hrho R L
  have hpoint (f : 𝔉) (e : E) : ‖value f e‖ ≤ weight e * ‖derivative f‖ := by
    have he : value f e = (weight e : ℂ) * derivative f e := toFun_apply_eq_weight_mul _ _ _ _ _ _ _ _ _ f e
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos e)]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero (derivative f) e)
      (hpos e).le
  let w (g : E) := ‖h g‖ * weight (x * g)
  have hwc : Continuous w := hh.norm.mul (hweight.comp (continuous_const.mul continuous_id))
  have hw : Integrable w measure := hwc.integrable_of_hasCompactSupport hc.norm.mul_right
  let C := ∫ g, w g ∂measure
  have hbound (f : 𝔉) : ‖A f‖ ≤ C * ‖derivative f‖ := by
    change ‖∫ g, integrand f g ∂measure‖ ≤ (∫ g, w g ∂measure) * ‖derivative f‖
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hw.mul_const _) (Eventually.of_forall fun g => ?_)
    change ‖h g * value f (x * g)‖ ≤ (‖h g‖ * weight (x * g)) * ‖derivative f‖
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpoint f _) (norm_nonneg _)
  refine { A with cont := ?_ }
  refine continuous_of_tendsto_nhds_zero A (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  have H : Continuous (fun f : 𝔉 => C * ‖derivative f‖) :=
    continuous_const.mul derivative.continuous.norm
  simpa only [map_zero, norm_zero, mul_zero] using (H.continuousAt (x := (0 : 𝔉))).tendsto

@[simp]
theorem UniformGrowthFrechetSpace.convolutionEvaluation_apply
    {h : E → ℂ} (hh : Continuous h) (hc : HasCompactSupport h) (x : E) (f : 𝔉) :
    UniformGrowthFrechetSpace.convolutionEvaluation hπ σ hsmooth hcalc rho hN hrho R L hh hc x f =
      coverRightConvolution hπ h (value f) x := rfl

namespace CoverLocalFinitenessData

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {iT : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  {Ua : simpleRelativeRoots iT ν → GroupScheme (Spec (CommRingCat.of F))}
  [∀ α, IsAffine (Ua α).X.left] {uMap : ∀ α, Ua α ⟶ G}
  [∀ α, IsClosedImmersion (uMap α).hom.hom.left]
  {t : simpleRelativeRoots iT ν → AdelicGroupPoints F T.toGrp} {r n : ℕ}
  {z : Fin r → AdelicGroupPoints F T.toGrp} {W : TopologicalSpace.Opens (Fin n → ℂ)}
  (D : LocalFinitenessCoverData π σ iT ν uMap t z)
  (X : CoverLocalFinitenessData E (simpleRelativeRoots iT ν) r n W) (hX : X.IsAdmissible π)

local notation "Δ" => simpleRelativeRoots iT ν
local notation "Q[" α "]" => AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (uMap α))
local notation "ParamModel" => 𝓘(ℂ, Fin n → ℂ)

/-- The pointwise probes of the three groups of equations in the covering system. -/
abbrev EquationIndex :=
  (X.Idx × E) ⊕ ((simpleRelativeRoots iT ν ⊕ Fin r) × E)

/-- Scalar equations formed from convolution, normalized constant-term and point evaluations.
The prescribed degrees give parameter-independent finite sums in the two polynomial equations. -/
def scalarEquation (hcompact : ∀ α, CompactSpace Q[α])
    (ix : X.EquationIndex) (s : W) : 𝔉 →L[ℂ] ℂ :=
  match ix with
  | Sum.inl (i, x) =>
    (∑ k, X.b i k s • UniformGrowthFrechetSpace.convolutionEvaluation hπ σ hsmooth hcalc rho
      hN hrho R L (hX.1 i k).1.1 (hX.1 i k).2.1 x) - X.c i s • eval x
  | Sum.inr (Sum.inl α, x) =>
    haveI := hcompact α
    ∑ k ∈ Finset.range (X.degree α + 1), (X.D α s).coeff k •
      UniformGrowthFrechetSpace.constantTermEvaluation (uMap α) hsmooth hcalc rho hN hrho R L
        hπ.isCoveringMap (D.isUnipotentLift α) (D.a α ^ k * x)
  | Sum.inr (Sum.inr j, x) =>
    ∑ k ∈ Finset.range (X.centralDegree j + 1), (X.centralD j s).coeff k •
      eval (D.central j ^ k * x)

theorem isAnalyticSystem_scalarEquation (hcompact : ∀ α, CompactSpace Q[α]) :
    IsAnalyticSystem ParamModel (X.scalarEquation hπ σ hsmooth hcalc rho hN hrho R L D hX hcompact)
      (fun _ _ => (0 : ℂ)) := by
  refine ⟨?_, fun _ _ => mdifferentiableOn_const⟩
  rintro (⟨i, x⟩ | ⟨α | j, x⟩)
  · have hb := isHolomorphicOperatorFamilyOn_sum_smul (I := ParamModel) (U := (univ : Set W))
      (Finset.univ : Finset (Fin (X.m i)))
      (fun k => UniformGrowthFrechetSpace.convolutionEvaluation hπ σ hsmooth hcalc rho hN hrho
        R L (hX.1 i k).1.1 (hX.1 i k).2.1 x)
      (fun k _ => hX.2.1 i k (ContinuousLinearMap.id ℂ ℂ))
    have hc : IsHolomorphicOperatorFamilyOn ParamModel
        (fun s => -(X.c i s • eval x)) (univ : Set W) := by
      intro f functional
      have h := (hX.2.2.1 i (ContinuousLinearMap.id ℂ ℂ)).neg.mul
        (mdifferentiableOn_const (c := functional (eval x f)))
      refine h.congr fun s _ => ?_
      change functional (-(X.c i s • eval x f)) = (-(X.c i s)) * functional (eval x f)
      rw [← neg_smul]
      exact functional.map_smul _ _
    change IsHolomorphicOperatorFamilyOn ParamModel
      (fun s => (∑ k, X.b i k s • UniformGrowthFrechetSpace.convolutionEvaluation hπ σ hsmooth
        hcalc rho hN hrho R L (hX.1 i k).1.1 (hX.1 i k).2.1 x) - X.c i s • eval x)
      (univ : Set W)
    simpa only [ContinuousLinearMap.id_apply, sub_eq_add_neg] using hb.add hc
  · let := hcompact α
    exact isHolomorphicOperatorFamilyOn_sum_smul _ _
      (fun k _ => hX.2.2.2.2.2.1 α k (ContinuousLinearMap.id ℂ ℂ))
  · exact isHolomorphicOperatorFamilyOn_sum_smul _ _
      (fun k _ => hX.2.2.2.2.2.2.2 j k (ContinuousLinearMap.id ℂ ℂ))

theorem systemSolutions_scalarEquation_eq (hcompact : ∀ α, CompactSpace Q[α]) (s : W) :
    systemSolutions (X.scalarEquation hπ σ hsmooth hcalc rho hN hrho R L D hX hcompact)
      (fun _ _ => (0 : ℂ)) s = X.solutions hπ D rho hN hrho hsmooth hcalc R L s := by
  ext f
  constructor
  · intro hf
    refine ⟨fun i x => ?_, fun α x => ?_, fun j x => ?_⟩
    · have h := hf (Sum.inl (i, x))
      simpa [scalarEquation, smul_eq_mul, sub_eq_zero, UniformGrowthFrechetSpace.evalCLM_apply] using h
    · have h := hf (Sum.inr (Sum.inl α, x))
      simpa [scalarEquation, smul_eq_mul, (hX.2.2.2.2.1 α s).2] using h
    · have h := hf (Sum.inr (Sum.inr j, x))
      simpa [scalarEquation, smul_eq_mul, UniformGrowthFrechetSpace.evalCLM_apply,
        (hX.2.2.2.2.2.2.1 j s).2.1] using h
  · intro hf
    rintro (⟨i, x⟩ | ⟨α | j, x⟩)
    · simpa [scalarEquation, smul_eq_mul, sub_eq_zero, UniformGrowthFrechetSpace.evalCLM_apply] using hf.1 i x
    · simpa [scalarEquation, smul_eq_mul, (hX.2.2.2.2.1 α s).2] using hf.2.1 α x
    · simpa [scalarEquation, smul_eq_mul, UniformGrowthFrechetSpace.evalCLM_apply,
        (hX.2.2.2.2.2.2.1 j s).2.1] using hf.2.2 j x

/-- The actual covering equations are the solution sets of a homogeneous scalar analytic
system when the rational quotients of the root radicals are compact. -/
def CoverMainSystemAnalyticStatement : Prop :=
  X.IsAdmissible π → (∀ α, CompactSpace Q[α]) →
    ∃ (eqn : X.EquationIndex → W → 𝔉 →L[ℂ] ℂ),
      IsAnalyticSystem ParamModel eqn (fun _ _ => (0 : ℂ)) ∧
      ∀ s : W, systemSolutions eqn (fun _ _ => (0 : ℂ)) s =
        X.solutions hπ D rho hN hrho hsmooth hcalc R L s

theorem coverMainSystemAnalytic :
    X.CoverMainSystemAnalyticStatement hπ σ hsmooth hcalc rho hN hrho R L D := by
  intro hX hcompact
  exact ⟨X.scalarEquation hπ σ hsmooth hcalc rho hN hrho R L D hX hcompact,
    X.isAnalyticSystem_scalarEquation hπ σ hsmooth hcalc rho hN hrho R L D hX hcompact,
    X.systemSolutions_scalarEquation_eq hπ σ hsmooth hcalc rho hN hrho R L D hX hcompact⟩

end CoverLocalFinitenessData

end Langlands.Covering.CentralCover
