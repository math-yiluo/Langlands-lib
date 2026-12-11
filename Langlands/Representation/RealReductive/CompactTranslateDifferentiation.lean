import Langlands.Analysis.FiniteDimensionalInterpolation
import Langlands.Representation.RealReductive.CompactTranslateSpherical
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Langlands.Representation.RealReductive.SmoothVectorsLie

/-! # Differentiation in the finite-dimensional space of compact translates -/

noncomputable section

open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Analysis

/-- In a finite-dimensional function space, differentiability of all evaluations gives a
derivative that is respected by every scalar-valued linear functional. -/
theorem exists_linearMap_hasDerivAt_of_eval {X : Type*} (V : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ V] (p : ℝ → V) (t : ℝ)
    (hp : ∀ x, DifferentiableAt ℝ (fun s => (p s : X → ℂ) x) t) :
    ∃ d : V, ∀ L : V →ₗ[ℂ] ℂ, HasDerivAt (fun s => L (p s)) (L d) t := by
  obtain ⟨m, pts, ℓ, hℓ, hrep⟩ := exists_interpolation V
  let q (j : Fin m) : V := ⟨ℓ j, hℓ j⟩
  have hsum (s : ℝ) : p s = ∑ j, (p s : X → ℂ) (pts j) • q j := by
    apply Subtype.ext
    funext x
    simpa [q, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using hrep (p s) (p s).2 x
  refine ⟨∑ j, deriv (fun s => (p s : X → ℂ) (pts j)) t • q j, fun L => ?_⟩
  have hterm (j : Fin m) : HasDerivAt (fun s => (p s : X → ℂ) (pts j) • L (q j))
      (deriv (fun s => (p s : X → ℂ) (pts j)) t • L (q j)) t := by
    convert (hp (pts j)).hasDerivAt.const_smul (L (q j)) using 1
    · funext s
      simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    · exact mul_comm _ _
  have hder := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  have heq : (fun s => L (p s)) = fun s => ∑ j, (p s : X → ℂ) (pts j) • L (q j) := by
    funext s
    exact congrArg L (hsum s) |>.trans (by rw [map_sum]; simp only [map_smul])
  simpa only [heq, map_sum, map_smul] using hder

end Langlands.Analysis

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

local instance compactDerivativeNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance compactDerivativeNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance compactDerivativeExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

theorem differentiableAt_rightExpCurve {w : G → ℂ}
    (hw : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ w) (g : G) (X : R.lieAlgebra) :
    DifferentiableAt ℝ (fun t : ℝ => w (g * R.exp (t • X))) 0 := by
  have h := R.contMDiffAt_iff_contDiffAt_mul_exp.mp (hw g)
  have hs : ContDiffAt ℝ ∞ (fun t : ℝ => t • X) 0 :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight X).contDiff.contDiffAt
  have hc := (ContDiffAt.comp (0 : ℝ) (by simpa only [zero_smul] using h) hs :
    ContDiffAt ℝ ∞ ((fun Y : R.lieAlgebra => w (g * R.exp Y)) ∘ (fun t : ℝ => t • X)) 0)
  exact hc.differentiableAt (by simp)

theorem differentiableAt_leftExpCurve {w : G → ℂ}
    (hw : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ w) (g : G) (X : R.lieAlgebra) :
    DifferentiableAt ℝ (fun t : ℝ => w (R.exp (t • X) * g)) 0 := by
  convert differentiableAt_rightExpCurve hw g (R.adjoint g⁻¹ X) using 1
  funext t
  rw [← (R.adjoint g⁻¹).map_smul, R.exp_adjoint_apply]
  simp [← mul_assoc]

variable {f : G → ℂ}

local notation "W" => compactTranslateSpace R f
local notation "K" => R.maximalCompact

/-- The one-parameter curve of a compact Lie algebra element, valued in the maximal compact. -/
def compactExpCurve (X : R.realKAlgebra) (t : ℝ) : K :=
  ⟨R.exp (t • (X : R.lieAlgebra)), R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t X.2)⟩

private def translateCurve (a b : ℝ → K) (t : ℝ) : W →ₗ[ℂ] W :=
  compactTranslateRepresentation (R := R) f ((a t)⁻¹, b t)

@[simp] private theorem translateCurve_apply (a b : ℝ → K) (t : ℝ) (w : W) (g : G) :
    (translateCurve a b t w : G → ℂ) g = (w : G → ℂ) ((a t : G) * g * (b t : G)) := by
  simp only [translateCurve, compactTranslateRepresentation_apply, Subgroup.coe_inv, inv_inv]

variable [FiniteDimensional ℂ (compactTranslateSpace R f)]

private def translateCurveDerivative (a b : ℝ → K)
    (h : ∀ (w : W) (g : G), DifferentiableAt ℝ (fun t => (translateCurve a b t w : G → ℂ) g) 0) :
    W →ₗ[ℂ] W where
  toFun w := (Langlands.Analysis.exists_linearMap_hasDerivAt_of_eval W
    (fun t => translateCurve a b t w) 0 (h w)).choose
  map_add' w₁ w₂ := by
    apply Subtype.ext
    funext g
    let L : W →ₗ[ℂ] ℂ := (LinearMap.proj g).comp (compactTranslateSpace R f).subtype
    let d (w : W) := (Langlands.Analysis.exists_linearMap_hasDerivAt_of_eval W
      (fun t => translateCurve a b t w) 0 (h w)).choose
    have hder (w : W) := (Langlands.Analysis.exists_linearMap_hasDerivAt_of_eval W
      (fun t => translateCurve a b t w) 0 (h w)).choose_spec L
    change L (d (w₁ + w₂)) = L (d w₁ + d w₂)
    exact (hder (w₁ + w₂)).unique (by simpa only [map_add] using (hder w₁).fun_add (hder w₂))
  map_smul' c w := by
    apply Subtype.ext
    funext g
    let L : W →ₗ[ℂ] ℂ := (LinearMap.proj g).comp (compactTranslateSpace R f).subtype
    let d (w : W) := (Langlands.Analysis.exists_linearMap_hasDerivAt_of_eval W
      (fun t => translateCurve a b t w) 0 (h w)).choose
    have hder (w : W) := (Langlands.Analysis.exists_linearMap_hasDerivAt_of_eval W
      (fun t => translateCurve (f := f) a b t w) 0 (h w)).choose_spec L
    change L (d (c • w)) = L (c • d w)
    exact (hder (c • w)).unique
      (by simpa only [map_smul] using (hder w).fun_const_smul c)

private theorem hasDerivAt_translateCurve (a b : ℝ → K)
    (h : ∀ (w : W) (g : G), DifferentiableAt ℝ (fun t => (translateCurve a b t w : G → ℂ) g) 0)
    (L : W →ₗ[ℂ] ℂ) (w : W) :
    HasDerivAt (fun t => L (translateCurve a b t w)) (L (translateCurveDerivative a b h w)) 0 :=
  (Langlands.Analysis.exists_linearMap_hasDerivAt_of_eval W
    (fun t => translateCurve a b t w) 0 (h w)).choose_spec L

variable (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)

omit [FiniteDimensional ℂ (compactTranslateSpace R f)] in
include hf in
private theorem differentiableAt_compactLeft (X : R.realKAlgebra) (w : W) (g : G) :
    DifferentiableAt ℝ (fun t => (translateCurve (compactExpCurve X) (fun _ => 1) t w : G → ℂ) g) 0 := by
  simpa [compactExpCurve] using
    differentiableAt_leftExpCurve (contMDiff_of_mem_compactTranslateSpace f hf w.2) g (X : R.lieAlgebra)

omit [FiniteDimensional ℂ (compactTranslateSpace R f)] in
include hf in
private theorem differentiableAt_compactRight (X : R.realKAlgebra) (w : W) (g : G) :
    DifferentiableAt ℝ (fun t => (translateCurve (fun _ => 1) (compactExpCurve X) t w : G → ℂ) g) 0 := by
  simpa [compactExpCurve] using
    differentiableAt_rightExpCurve (contMDiff_of_mem_compactTranslateSpace f hf w.2) g (X : R.lieAlgebra)

/-- The derivative of pullback by `g ↦ exp(t X) g` on the compact translate space. -/
def compactTranslateLeftDerivative (X : R.realKAlgebra) : W →ₗ[ℂ] W :=
  translateCurveDerivative (compactExpCurve X) (fun _ => 1) (differentiableAt_compactLeft hf X)

/-- The derivative of pullback by `g ↦ g exp(t X)` on the compact translate space. -/
def compactTranslateRightDerivative (X : R.realKAlgebra) : W →ₗ[ℂ] W :=
  translateCurveDerivative (fun _ => 1) (compactExpCurve X) (differentiableAt_compactRight hf X)

theorem hasDerivAt_compactTranslateLeft (X : R.realKAlgebra) (L : W →ₗ[ℂ] ℂ) (w : W) :
    HasDerivAt (fun t => L (compactTranslateRepresentation f ((compactExpCurve X t)⁻¹, 1) w))
      (L (compactTranslateLeftDerivative hf X w)) 0 :=
  hasDerivAt_translateCurve (compactExpCurve X) (fun _ => 1) (differentiableAt_compactLeft hf X) L w

theorem hasDerivAt_compactTranslateLeft_apply (X : R.realKAlgebra) (w : W) (g : G) :
    HasDerivAt (fun t : ℝ => (w : G → ℂ) (R.exp (t • (X : R.lieAlgebra)) * g))
      ((compactTranslateLeftDerivative hf X w : G → ℂ) g) 0 := by
  simpa [translateCurve, compactExpCurve] using
    hasDerivAt_compactTranslateLeft hf X ((LinearMap.proj g).comp (compactTranslateSpace R f).subtype) w

theorem hasDerivAt_compactTranslateRight_apply (X : R.realKAlgebra) (w : W) (g : G) :
    HasDerivAt (fun t : ℝ => (w : G → ℂ) (g * R.exp (t • (X : R.lieAlgebra))))
      ((compactTranslateRightDerivative hf X w : G → ℂ) g) 0 := by
  simpa [translateCurve, compactExpCurve, compactTranslateRightDerivative] using
    hasDerivAt_translateCurve (fun _ => 1) (compactExpCurve X) (differentiableAt_compactRight hf X)
      ((LinearMap.proj g).comp (compactTranslateSpace R f).subtype) w

end Langlands.RealReductive
