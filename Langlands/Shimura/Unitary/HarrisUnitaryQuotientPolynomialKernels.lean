import Langlands.Geometry.Manifold.SquareSumInteriorBound
import Langlands.Shimura.Unitary.HarrisUnitaryQuotientFiniteDimension

/-! # Finite-dimensional polynomial kernels on the compact Harris quotient -/

noncomputable section

open scoped Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.Geometry.Manifold Langlands.QuotientIntegration

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "hU" => isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)
local notation "IU" => 𝓘(ℝ, 𝔤₀)

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "FΔ" => harrisUnitarySmoothQuotient n I d Δ
local notation "q" => leftQuotientMap Δ
local notation "Dᵣ" => harrisUnitaryRealRightAction Δ

private def quotientPullback : FΔ →ₗ[ℂ] (G¹ → ℂ) where
  toFun f x := f.val (q x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem quotientPullback_directional (Y : 𝔤₀) (f : FΔ) (x : G¹) :
    letI := (hU).chartedSpace
    letI := (hU).lieGroup ∞
    groupDirectionalValue IU Y (quotientPullback Δ f) x = quotientPullback Δ (Dᵣ Y f) x := by
  let h := hU
  letI := h.chartedSpace
  letI := h.lieGroup ∞
  let g (u : G¹) := f.val (q (x * u))
  let φ (Y : 𝔤₀) := g (h.expG Y)
  have hg : ContMDiff IU 𝓘(ℝ, ℂ) ∞ g :=
    (contMDiff_harrisUnitarySmoothQuotient_pullback Δ f).comp (contMDiff_const.mul contMDiff_id)
  have hφ : ContDiff ℝ ∞ φ := (hg.comp h.contMDiff_expG).contDiff
  have harg : (chartAt 𝔤₀ (1 : G¹)) 1 = 0 := h.chart_self 1
  have hfun : g ∘ (chartAt 𝔤₀ (1 : G¹)).symm = φ := by
    funext Y
    change g (1 * h.expG Y) = g (h.expG Y)
    rw [one_mul]
  have heq : mvfderiv IU g 1 = fderiv ℝ φ 0 := by
    have hd := ((hg 1).mdifferentiableAt (by simp)).mvfderiv
    simpa [writtenInExtChartAt, harg, hfun, chartAt_self_eq] using hd
  have hd := (hφ.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).smul_const Y) (by simp)
  rw [one_smul] at hd
  have hright := harrisUnitaryRealRightAction_hasDerivAt_exp Δ Y f (q x) 0
  simp only [zero_smul, harrisUnitaryExp, IsExpLieAlgebra.expG_zero, mul_one,
    leftQuotientMap_apply, rightTranslate_mk] at hright
  change mvfderiv IU g 1 Y = (Dᵣ Y f).val (q x)
  rw [heq]
  exact hd.unique hright

/-- The sum of the squares of the real right derivatives along finitely many
norm-one Lie directions, acting on smooth quotient functions. -/
def harrisUnitarySquareSumOperator {m : ℕ} (X : Fin m → 𝔤₀) : Module.End ℂ FΔ :=
  ∑ i, Dᵣ (X i) ^ 2

variable [CompactSpace (LeftQuotient Δ)]

/-- Polynomial kernels of the sum of squares of spanning norm-one directions
are finite-dimensional on the compact left quotient. -/
theorem finiteDimensional_harrisUnitarySmoothQuotient_squareSumKernel
    {m : ℕ} (X : Fin m → 𝔤₀) (hX : Submodule.span ℝ (Set.range X) = ⊤)
    (p : Polynomial ℂ) (hp : p.Monic) :
    FiniteDimensional ℂ
      (LinearMap.ker (Polynomial.aeval (harrisUnitarySquareSumOperator Δ X) p)) := by
  change FiniteDimensional ℂ (LinearMap.ker (Polynomial.aeval (∑ i, Dᵣ (X i) ^ 2) p))
  let h := hU
  letI := h.chartedSpace
  letI := h.lieGroup ∞
  let E := LinearMap.ker (Polynomial.aeval (∑ i, Dᵣ (X i) ^ 2) p)
  let b := Module.finBasis ℝ 𝔤₀
  have hb (i : Fin (Module.finrank ℝ 𝔤₀)) : ∃ C : ℝ, ∀ (f : E),
      (∀ y : LeftQuotient Δ, ‖f.val.val y‖ ≤ 1) →
      ∀ y, ‖(Dᵣ (b i) f.val).val y‖ ≤ C := by
    obtain ⟨C, _, hC⟩ :=
      exists_directional_bound_of_squareSum_polynomial X Dᵣ (quotientPullback Δ)
        (quotientPullback_directional Δ) hX
        (contMDiff_harrisUnitarySmoothQuotient_pullback Δ) p hp (b i)
    refine ⟨C, fun f hf y => ?_⟩
    refine Quotient.inductionOn' y (fun x => ?_)
    exact hC f.val (LinearMap.mem_ker.mp f.property) (fun x => hf (q x)) x
  choose C hC using hb
  exact finiteDimensional_harrisUnitarySmoothQuotient_of_derivative_bounds Δ b E C hC

end Langlands.Shimura
