import Langlands.Geometry.Manifold.LieGroupEllipticEstimateProof

/-! # Interior estimates for elliptic word equations defined near the identity -/

noncomputable section

universe u v

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

open Langlands.Analysis

/-- In any prescribed open neighborhood of the identity, the elliptic word equation
controls the derivatives at the identity by the supremum on a compact subset.
The solution is represented at each point by a smooth germ satisfying the equation there. -/
def LieGroupLocalEllipticEstimateStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type v) [TopologicalSpace H] [ChartedSpace E H] [Group H]
    [LieGroup 𝓘(ℝ, E) ∞ H] (n r : ℕ) (X : Fin n → GroupLieAlgebra 𝓘(ℝ, E) H)
    (Ptop Plow : MonoidAlgebra ℂ (FreeMonoid (Fin n))),
    (∀ w ∈ Ptop.coeff.support, w.length = r) →
    (∀ w ∈ Plow.coeff.support, w.length < r) →
    (∀ ξ : GroupLieAlgebra 𝓘(ℝ, E) H →ₗ[ℝ] ℝ, ξ ≠ 0 → lieWordSymbol X ξ Ptop ≠ 0) →
    ∀ (Q : MonoidAlgebra ℂ (FreeMonoid (Fin n))) (O : Set H), IsOpen O → 1 ∈ O →
      ∃ (K : Set H) (C : ℝ), IsCompact K ∧ K ⊆ O ∧ 0 ≤ C ∧
        ∀ φ : H → ℂ,
          (∀ x ∈ O, ∃ f : H → ℂ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f ∧
            φ =ᶠ[𝓝 x] f ∧ lieWordAction X (Ptop + Plow) f x = 0) →
          ∀ (g : H → ℂ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g → φ =ᶠ[𝓝 1] g →
          ∀ M : ℝ, (∀ x ∈ K, ‖φ x‖ ≤ M) → ‖lieWordAction X Q g 1‖ ≤ C * M

set_option maxHeartbeats 600000 in
theorem lieGroupLocalEllipticEstimate : LieGroupLocalEllipticEstimateStatement.{u, v} := by
  intro E _ _ _ H _ _ _ _ n r X Ptop Plow hPtop hPlow hell Q O hO hO₁
  classical
  let d := Module.finrank ℝ E
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) := toEuclidean
  let chart := extChartAt 𝓘(ℝ, E) (1 : H)
  let S := L.symm ⁻¹' chart.target
  let ψ := chart.symm ∘ L.symm
  let x₀ := L (chart 1)
  obtain ⟨D, V, hS, hx₀, hψ₀, hψ, hD, hcoeff, hellD, haction, hexp⟩ :=
    exists_lieWordCoordinateOperator X Ptop Plow hPtop hPlow hell
  change ψ x₀ = 1 at hψ₀
  let S₀ := S ∩ ψ ⁻¹' O
  have hS₀ : IsOpen S₀ := hψ.continuousOn.isOpen_inter_preimage hS hO
  have hx₀' : x₀ ∈ S₀ := ⟨hx₀, by change ψ x₀ ∈ O; rw [hψ₀]; exact hO₁⟩
  obtain ⟨R, _, hRS, Cm, hCm, hbound⟩ :=
    exists_localElliptic_interior_derivative_bounds D hD hS₀
      (fun k W => (hcoeff k W).mono inter_subset_left) hx₀' hellD
  let K := ψ '' closedBall x₀ R
  have hK : IsCompact K :=
    (isCompact_closedBall x₀ R).image_of_continuousOn (hψ.continuousOn.mono (hRS.trans inter_subset_left))
  have hKO : K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hRS hx).2
  let C := ∑ w ∈ Q.coeff.support, ‖Q.coeff w‖ *
    ∑ k ∈ Finset.range (w.length + 1), ∑ W : Fin k → Fin d,
      ‖vectorFieldWordCoeff V w.toList k W x₀‖ * Cm k
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun w _ => mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun W _ => mul_nonneg (norm_nonneg _) (hCm k))
  refine ⟨K, C, hK, hKO, hC, fun φ hLocal g hg hOne M hM => ?_⟩
  have hChartGerm {f : H → ℂ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S)
      (he : φ =ᶠ[𝓝 (ψ x)] f) : φ ∘ ψ =ᶠ[𝓝 x] f ∘ ψ :=
    he.comp_tendsto (hψ.continuousOn.continuousAt (hS.mem_nhds hx)).tendsto
  have hu : ContDiffOn ℝ ∞ (φ ∘ ψ) S₀ := by
    intro x hx
    obtain ⟨f, hf, he, _⟩ := hLocal (ψ x) hx.2
    have huf : ContDiffOn ℝ ∞ (f ∘ ψ) S :=
      contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hψ)
    have he' := (hChartGerm hx.1 he).filter_mono (nhdsWithin_le_nhds (s := S₀))
    exact (he'.congr_contDiffWithinAt_of_mem hx).mpr ((huf.mono inter_subset_left) x hx)
  have hEqn (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ S₀) : D.action (φ ∘ ψ) x = 0 := by
    obtain ⟨f, hf, he, hfEqn⟩ := hLocal (ψ x) hx.2
    have hDeriv (k : ℕ) : iteratedFDeriv ℝ k (φ ∘ ψ) x = iteratedFDeriv ℝ k (f ∘ ψ) x :=
      ((hChartGerm hx.1 he).iteratedFDeriv ℝ k).eq_of_nhds
    have heq : D.action (φ ∘ ψ) x = D.action (f ∘ ψ) x := by
      simp only [CoordinateScalarOperator.action, hDeriv]
    exact heq.trans ((haction f hf x hx.1).trans hfEqn)
  have hnorm := hbound (φ ∘ ψ) hu hEqn M (fun x hx => hM _ ⟨x, hx, rfl⟩)
  have hOne' : φ =ᶠ[𝓝 (ψ x₀)] g := hψ₀.symm ▸ hOne
  have hkg (k : ℕ) : ‖iteratedFDeriv ℝ k (g ∘ ψ) x₀‖ ≤ Cm k * M := by
    rw [← ((hChartGerm hx₀ hOne').iteratedFDeriv ℝ k).eq_of_nhds]
    exact hnorm k
  have hw (w : FreeMonoid (Fin n)) :
      ‖(lieWordDerivative X w : (H → ℂ) → H → ℂ) g (ψ x₀)‖ ≤
        (∑ k ∈ Finset.range (w.length + 1), ∑ W : Fin k → Fin d,
          ‖vectorFieldWordCoeff V w.toList k W x₀‖ * Cm k) * M := by
    rw [hexp g hg w w.length le_rfl x₀ hx₀, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun W _ => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hprod : ∏ q, ‖e (W q)‖ = 1 :=
      Finset.prod_eq_one fun q _ => (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 (W q)
    rw [hprod, mul_one]
    exact hkg k
  rw [← hψ₀]
  calc
    _ ≤ ∑ w ∈ Q.coeff.support, ‖Q.coeff w * (lieWordDerivative X w : (H → ℂ) → H → ℂ) g (ψ x₀)‖ := by
      simp only [lieWordAction, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact norm_sum_le _ _
    _ ≤ ∑ w ∈ Q.coeff.support, ‖Q.coeff w‖ *
        ((∑ k ∈ Finset.range (w.length + 1), ∑ W : Fin k → Fin d,
          ‖vectorFieldWordCoeff V w.toList k W x₀‖ * Cm k) * M) := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hw w) (norm_nonneg _)
    _ = _ := by
      dsimp only [C]
      rw [Finset.sum_mul (s := Q.coeff.support)]
      exact Finset.sum_congr rfl fun w _ => (mul_assoc _ _ _).symm

end Langlands.Geometry.Manifold
