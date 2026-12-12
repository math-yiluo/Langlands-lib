import Langlands.Representation.RealReductive.InvariantIntegralWallExtension
import Langlands.Representation.RealReductive.InvariantIntegralLocalModel

/-!
# Weighted bounds on `H̃''` from the regular points

Let `E` be smooth on the set `H̃''` of the ρ-cover where no imaginary root character is `1`.
If the weighted derivative `(1 + σ(h))^r ‖∂(u) E(x)‖` is bounded by `K` at the regular points,
it is bounded by `K` on `H̃''` (`weightedNorm_le_of_regular`): in the exponential chart at a
point of `H̃''` both factors are continuous and the regular points are dense.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Topology
open Filter Set

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
  (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

include hR hh hP in
/-- **Weighted bounds from the regular points.** If `E` is smooth on `H̃''` and
`(1 + σ(h))^r ‖∂(u) E(x)‖ ≤ K` at the regular points `x = (h, z)`, the bound holds on
`H̃''`. -/
theorem weightedNorm_le_of_regular {E : R.rhoCover 𝔥 P → ℂ}
    (hE : R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) E)
    (word : List (R.cartanZeroLieAlgebra 𝔥)) {r K : ℝ}
    (hK : ∀ y ∈ R.rhoCoverRegularSet 𝔥 P,
      (1 + R.cartanLength ((((y : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ r *
        ‖R.rhoCoverIteratedDerivative 𝔥 P word E y‖ ≤ K)
    (x : R.rhoCover 𝔥 P) (hx : x ∈ R.rhoCoverImaginaryRegularSet 𝔥 P) :
    (1 + R.cartanLength ((((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ r *
      ‖R.rhoCoverIteratedDerivative 𝔥 P word E x‖ ≤ K := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_ball_chartRoot x
  set Ω := Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ ∩
    chartRegular x (R.IsImaginaryCartanRoot 𝔥) with hΩdef
  have hΩ : IsOpen Ω := Metric.isOpen_ball.inter (isOpen_chartRegular x _)
  have h0Ω : (0 : R.cartanZeroLieAlgebra 𝔥) ∈ Ω := by
    refine ⟨Metric.mem_ball_self hρ0, (mul_rhoCoverExp_mem_iff hR hh hP x _ 0).1 ?_⟩
    rw [rhoCoverExp_zero hR hh hP, mul_one]
    exact hx
  have hsm : ContDiffOn ℝ ∞ (fun Y => E (x * R.rhoCoverExp hR hh hP Y)) Ω := fun Y hY =>
    (contDiffAt_mul_rhoCoverExp hR hh hP hE x
      ((mul_rhoCoverExp_mem_iff hR hh hP x _ Y).2 hY.2)).contDiffWithinAt
  have hlt : ((word.length : ℕ) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_lt_coe.2 (ENat.natCast_lt_top _)
  have hci : ContinuousOn (iteratedFDeriv ℝ word.length
      (fun Y => E (x * R.rhoCoverExp hR hh hP Y))) Ω :=
    (hsm.continuousOn_iteratedFDerivWithin hlt.le hΩ.uniqueDiffOn).congr
      (fun z hz => (iteratedFDerivWithin_of_isOpen _ hΩ hz).symm)
  have hval : ∀ Y ∈ Ω,
      R.rhoCoverIteratedDerivative 𝔥 P word E (x * R.rhoCoverExp hR hh hP Y) =
        iteratedFDeriv ℝ word.length (fun Y => E (x * R.rhoCoverExp hR hh hP Y)) Y
          word.get := by
    intro Y hY
    rw [rhoCoverIteratedDerivative_mul_rhoCoverExp hR hh hP,
      ← Langlands.Analysis.lineDerivWord_ofFn hΩ hsm _ word.get Y hY, List.ofFn_get]
  have hpt : Continuous fun Y : R.cartanZeroLieAlgebra 𝔥 =>
      (((((x * R.rhoCoverExp hR hh hP Y : R.rhoCover 𝔥 P) :
        R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp (continuous_const.mul (R.continuous_rhoCoverExp hR hh hP)))))
  have hσ : Continuous fun Y : R.cartanZeroLieAlgebra 𝔥 =>
      (1 + R.cartanLength (((((x * R.rhoCoverExp hR hh hP Y : R.rhoCover 𝔥 P) :
        R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ r :=
    (continuous_const.add (R.continuous_cartanLength_of_traceForm.comp hpt)).rpow_const
      fun Y => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (R.cartanLength_nonneg _)))
  have hg : ContinuousAt (fun Y : R.cartanZeroLieAlgebra 𝔥 =>
      (1 + R.cartanLength (((((x * R.rhoCoverExp hR hh hP Y : R.rhoCover 𝔥 P) :
        R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ r *
      ‖iteratedFDeriv ℝ word.length
        (fun Y => E (x * R.rhoCoverExp hR hh hP Y)) Y word.get‖) 0 :=
    hσ.continuousAt.mul ((continuous_eval_const _).continuousAt.comp
      (hci.continuousAt (hΩ.mem_nhds h0Ω))).norm
  have h0 := subset_closure_chartRegular hR hh hP hρ hΩ inter_subset_left (fun _ => True) h0Ω
  have key := Langlands.Analysis.le_of_mem_closure_of_forall_le h0 hg
    (continuousAt_const (y := K)) fun Y hY => ?_
  · rwa [← hval 0 h0Ω, rhoCoverExp_zero hR hh hP, mul_one] at key
  · rw [← hval Y hY.1]
    exact hK _ ((mul_rhoCoverExp_mem_regularSet_iff hR hh hP x Y).2 hY.2)

end Langlands.RealReductive.RealReductiveGroup

end
