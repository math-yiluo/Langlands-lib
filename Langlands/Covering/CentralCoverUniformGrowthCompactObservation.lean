import Langlands.Covering.CentralCoverScalarEquations
import Langlands.Covering.CentralCoverCompactKernelAverage
import Langlands.Representation.Unitary.CompactIsotypicCompleteness

/-! # Compact averages as continuous linear forms on the spaces of uniform moderate growth

For a compact subgroup `B` of a finite central covering `E` with a finite Borel measure `ν` and a
continuous weight `a` on `B`, the compact right average `∫_B a(k) f(x k) dν(k)` at a point `x`
is a continuous linear form on `UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L`
(`exists_compactAverageCLM`). When `ν` is a left-invariant open-positive probability measure,
the averages against the isotypic weights of the continuous irreducible unitary matrix
representations of `B` separate the points of that space
(`eq_zero_of_forall_compactAverage_isotypicWeight_eq_zero`).
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology Matrix
open scoped Classical CategoryTheory.MonObj ENNReal Manifold

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G}
  (σ : rationalSubgroup F G →* E)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (R : ℝ) (L : Subgroup E)
  (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

local notation "𝔉" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "value" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L

/-- The compact right average at a point `x`, `f ↦ ∫_B a(k) f(x k) dν(k)`, is a continuous
linear form on the space of uniform moderate growth. -/
theorem exists_compactAverageCLM (hπ : IsFiniteCentralCovering π) (ν : Measure B)
    [IsFiniteMeasure ν] (a : C(B, ℂ)) (x : E) :
    ∃ ℓ : 𝔉 →L[ℂ] ℂ, ∀ f : 𝔉, ℓ f = coverRightCompactKernelAverage B ν a (value f) x := by
  let := UniformGrowthFrechetSpace.isTopologicalAddGroup hsmooth hcalc rho π σ hN hrho R L
    hπ.isCoveringMap
  let integrand (f : 𝔉) (k : B) := a k * value f (x * (k : E))
  have hcont (f : 𝔉) : Continuous (integrand f) :=
    a.continuous.mul (f.property.2.1.comp (continuous_const.mul continuous_subtype_val))
  have hint (f : 𝔉) : Integrable (integrand f) ν :=
    (hcont f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A : 𝔉 →ₗ[ℂ] ℂ :=
    { toFun := fun f => coverRightCompactKernelAverage B ν a (value f) x
      map_add' := by
        intro f g
        change (∫ k, a k * (value f (x * (k : E)) + value g (x * (k : E))) ∂ν) =
          (∫ k, integrand f k ∂ν) + (∫ k, integrand g k ∂ν)
        simp only [mul_add]
        exact integral_add (hint f) (hint g)
      map_smul' := by
        intro c f
        change (∫ k, a k * (c * value f (x * (k : E))) ∂ν) = c * (∫ k, integrand f k ∂ν)
        simp only [mul_left_comm (a _) c, ← integral_const_mul, integrand] }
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
    have he : value f e = (weight e : ℂ) * derivative f e :=
      toFun_apply_eq_weight_mul _ _ _ _ _ _ _ _ _ f e
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos e)]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero (derivative f) e)
      (hpos e).le
  let w (k : B) := ‖a k‖ * weight (x * (k : E))
  have hwc : Continuous w :=
    a.continuous.norm.mul (hweight.comp (continuous_const.mul continuous_subtype_val))
  have hw : Integrable w ν := hwc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let C := ∫ k, w k ∂ν
  have hbound (f : 𝔉) : ‖A f‖ ≤ C * ‖derivative f‖ := by
    change ‖∫ k, integrand f k ∂ν‖ ≤ (∫ k, w k ∂ν) * ‖derivative f‖
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hw.mul_const _) (Eventually.of_forall fun k => ?_)
    change ‖a k * value f (x * (k : E))‖ ≤ (‖a k‖ * weight (x * (k : E))) * ‖derivative f‖
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpoint f _) (norm_nonneg _)
  refine ⟨{ A with cont := ?_ }, fun f => rfl⟩
  refine continuous_of_tendsto_nhds_zero A (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  have H : Continuous (fun f : 𝔉 => C * ‖derivative f‖) :=
    continuous_const.mul derivative.continuous.norm
  simpa only [map_zero, norm_zero, mul_zero] using (H.continuousAt (x := (0 : 𝔉))).tendsto

/-- **Separation by isotypic averages.** Let `ν` be a left-invariant open-positive probability
measure on the compact subgroup `B`. An element of the space of uniform moderate growth whose
averages `∫_B d · conj (tr τ(k)) f(x k) dν(k)` vanish at every point `x`, for every continuous
irreducible unitary matrix representation `τ` of `B`, is zero. -/
theorem eq_zero_of_forall_compactAverage_isotypicWeight_eq_zero (ν : Measure B)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure] (f : 𝔉)
    (h : ∀ (n : ℕ) (τ : B →* Matrix (Fin n) (Fin n) ℂ) (hτc : Continuous τ),
      (∀ k, τ k ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      (∀ W : Submodule ℂ (Fin n → ℂ), (∀ k, ∀ y ∈ W, τ k *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) →
      ∀ x : E, coverRightCompactKernelAverage B ν
        (Langlands.Archimedean.isotypicWeight τ hτc) (value f) x = 0) :
    f = 0 := by
  apply UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho R L
  funext x
  have hφ : Continuous (fun k : B => value f (x * (k : E))) :=
    f.property.2.1.comp (continuous_const.mul continuous_subtype_val)
  have h0 := Langlands.Analysis.eq_zero_of_forall_integral_isotypicWeight_mul_eq_zero ν hφ
    (fun n τ hτc hτu hτi y => by
      have hy := h n τ hτc hτu hτi (x * (y : E))
      simpa only [coverRightCompactKernelAverage, Subgroup.coe_mul, mul_assoc] using hy)
  have h1 := congrFun h0 1
  simp only [OneMemClass.coe_one, mul_one, Pi.zero_apply] at h1
  rw [h1]
  rfl

/-- **Separation by isotypic averages** for continuous functions on the covering. -/
theorem eq_zero_of_continuous_of_forall_compactAverage_isotypicWeight_eq_zero
    (ν : Measure B) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure]
    {u : E → ℂ} (hu : Continuous u)
    (h : ∀ (n : ℕ) (τ : B →* Matrix (Fin n) (Fin n) ℂ) (hτc : Continuous τ),
      (∀ k, τ k ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      (∀ W : Submodule ℂ (Fin n → ℂ), (∀ k, ∀ y ∈ W, τ k *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) →
      ∀ x : E, coverRightCompactKernelAverage B ν
        (Langlands.Archimedean.isotypicWeight τ hτc) u x = 0) :
    u = 0 := by
  funext x
  have hφ : Continuous (fun k : B => u (x * (k : E))) :=
    hu.comp (continuous_const.mul continuous_subtype_val)
  have h0 := Langlands.Analysis.eq_zero_of_forall_integral_isotypicWeight_mul_eq_zero ν hφ
    (fun n τ hτc hτu hτi y => by
      have hy := h n τ hτc hτu hτi (x * (y : E))
      simpa only [coverRightCompactKernelAverage, Subgroup.coe_mul, mul_assoc] using hy)
  have h1 := congrFun h0 1
  simp only [OneMemClass.coe_one, mul_one, Pi.zero_apply] at h1
  exact h1

end Langlands.Covering.CentralCover
