import Langlands.Representation.RealReductive.CartanClosedOrbit
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # The norm minimum on a closed adjoint orbit -/

noncomputable section

set_option autoImplicit false

open LieAlgebra NormedSpace Langlands.Shimura

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

private theorem hasDerivAt_traceForm_exp_product
    {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
    (σ : AlgebraInvolution ℝ A) (X Z : A) :
    HasDerivAt (fun t : ℝ =>
      let Y := NormedSpace.exp (t • Z) * X * NormedSpace.exp (t • -Z)
      involutionTraceForm σ Y Y)
      (2 * involutionTraceForm σ (Z * X - X * Z) X) 0 := by
  let ψ (t : ℝ) := NormedSpace.exp (t • Z) * X * NormedSpace.exp (t • -Z)
  have hψ0 : ψ 0 = X := by simp [ψ, NormedSpace.exp_zero]
  have hderiv (W : A) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • W)) W 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const W (0 : ℝ)
  have hψd : HasDerivAt ψ (Z * X - X * Z) 0 := by
    have h := ((hderiv Z).mul_const X).fun_mul (hderiv (-Z))
    simpa only [ψ, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_neg,
      ← sub_eq_add_neg] using h
  let B := (involutionTraceForm σ).toContinuousBilinearMap
  have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := B)
    (fun _ => hψd) (fun _ => hψd)
  simp only [hψ0, B, LinearMap.toContinuousBilinearMap_apply] at h
  rw [involutionTraceForm_comm σ X (Z * X - X * Z), ← two_mul] at h
  exact h

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- The quadratic form of the positive involution trace form on the Lie algebra. -/
def lieAlgebraTraceQuadratic (X : R.lieAlgebra) : ℝ :=
  involutionTraceForm R.dagger (X : A) X

private theorem involutionTraceForm_bracket_adjoint (X Y Z : R.lieAlgebra) :
    involutionTraceForm R.dagger (⁅X, Y⁆ : R.lieAlgebra) Z =
      involutionTraceForm R.dagger (Y : A) (⁅R.daggerLie X, Z⁆ : R.lieAlgebra) := by
  change involutionTraceForm R.dagger ((X : A) * Y - (Y : A) * X) Z =
    involutionTraceForm R.dagger Y (R.dagger (X : A) * Z - (Z : A) * R.dagger X)
  simp only [map_sub, LinearMap.sub_apply]
  rw [involutionTraceForm_mul_left R.dagger (X : A) (Y : A) (Z : A),
    involutionTraceForm_mul_right R.dagger (X : A) (Y : A) (Z : A)]

private theorem hasDerivAt_traceQuadratic_adjoint_exp (X Z : R.lieAlgebra) :
    HasDerivAt (fun t : ℝ => R.lieAlgebraTraceQuadratic (R.adjoint (R.exp (t • Z)) X))
      (2 * involutionTraceForm R.dagger (⁅Z, X⁆ : R.lieAlgebra) X) 0 := by
  let ψ (t : ℝ) :=
    NormedSpace.exp (t • (Z : A)) * (X : A) * NormedSpace.exp (t • (-(Z : A)))
  have hψ (t : ℝ) : ((R.adjoint (R.exp (t • Z)) X : R.lieAlgebra) : A) = ψ t := by
    rw [R.coe_adjoint_apply, ← map_inv, ← R.exp_neg, R.coe_toUnits_exp, R.coe_toUnits_exp]
    simp only [ψ, SetLike.val_smul, smul_neg]
    rfl
  change HasDerivAt _ (2 * involutionTraceForm R.dagger ((Z : A) * X - (X : A) * Z) X) 0
  simpa only [lieAlgebraTraceQuadratic, hψ, ψ] using
    hasDerivAt_traceForm_exp_product R.dagger (X : A) (Z : A)

private theorem lie_eq_zero_of_traceQuadratic_min {X : R.lieAlgebra}
    (hX : ∀ g : G, R.lieAlgebraTraceQuadratic X ≤ R.lieAlgebraTraceQuadratic (R.adjoint g X)) :
    ⁅X, R.daggerLie X⁆ = 0 := by
  let Z : R.lieAlgebra := ⁅X, R.daggerLie X⁆
  have hmin : IsLocalMin (fun t : ℝ => R.lieAlgebraTraceQuadratic
      (R.adjoint (R.exp (t • Z)) X)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have hz : R.adjoint (R.exp ((0 : ℝ) • Z)) X = X := by simp
    simpa only [hz] using hX (R.exp (t • Z))
  have hder := hmin.hasDerivAt_eq_zero (R.hasDerivAt_traceQuadratic_adjoint_exp X Z)
  have he : involutionTraceForm R.dagger (⁅Z, X⁆ : R.lieAlgebra) X =
      involutionTraceForm R.dagger (Z : A) Z := by
    rw [← lie_skew Z X, NegMemClass.coe_neg, map_neg, LinearMap.neg_apply,
      R.involutionTraceForm_bracket_adjoint, ← lie_skew (R.daggerLie X) X,
      NegMemClass.coe_neg, map_neg, neg_neg]
  rw [he] at hder
  by_contra hn
  have hz : (Z : A) ≠ 0 := fun h => hn (Subtype.ext h)
  have hpos := involutionTraceForm_self_pos R.dagger_isPositive hz
  linarith

@[reducible] private def lieAlgebraTraceCore : InnerProductSpace.Core ℝ R.lieAlgebra where
  inner X Y := involutionTraceForm R.dagger (X : A) Y
  conj_inner_symm X Y := involutionTraceForm_comm R.dagger Y X
  re_inner_nonneg X := by
    by_cases h : X = 0
    · subst X
      change 0 ≤ involutionTraceForm R.dagger (0 : A) 0
      simp
    · exact (involutionTraceForm_self_pos R.dagger_isPositive
        (fun he => h (Subtype.ext he))).le
  add_left X Y Z := by
    change involutionTraceForm R.dagger ((X : A) + Y) Z =
      involutionTraceForm R.dagger (X : A) Z + involutionTraceForm R.dagger (Y : A) Z
    rw [map_add, LinearMap.add_apply]
  smul_left X Y r := by
    change involutionTraceForm R.dagger (r • (X : A)) Y =
      r * involutionTraceForm R.dagger (X : A) Y
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  definite X h := by
    by_contra hn
    exact (involutionTraceForm_self_pos R.dagger_isPositive
      (fun he => hn (Subtype.ext he))).ne' h

/-- A closed adjoint orbit contains an element that commutes with its image under the involution. -/
theorem exists_adjoint_commutes_daggerLie_of_isClosed (X : R.lieAlgebra)
    (hclosed : IsClosed (R.lieAlgebraAdjointOrbit X)) :
    ∃ g : G, ⁅R.adjoint g X, R.daggerLie (R.adjoint g X)⁆ = 0 := by
  let O := R.lieAlgebraAdjointOrbit X
  have hn : O.Nonempty := ⟨X, 1, by change R.adjoint 1 X = X; simp⟩
  let T := (inferInstance : TopologicalSpace R.lieAlgebra)
  have hT : T = moduleTopology ℝ R.lieAlgebra :=
    topologicalSpace_eq_moduleTopology_of_normed (R.lieAlgebra)
  let core : InnerProductSpace.Core ℝ R.lieAlgebra := R.lieAlgebraTraceCore
  let normG := core.toNormedAddCommGroup
  let : NormedAddCommGroup R.lieAlgebra := normG
  let : MetricSpace R.lieAlgebra := normG.toMetricSpace
  let : PseudoMetricSpace R.lieAlgebra := normG.toMetricSpace.toPseudoMetricSpace
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  let T' := normG.toMetricSpace.toUniformSpace.toTopologicalSpace
  have hT' : T' = moduleTopology ℝ R.lieAlgebra :=
    @topologicalSpace_eq_moduleTopology_of_normed R.lieAlgebra normG inferInstance inferInstance
  have hc : @IsClosed R.lieAlgebra T' O :=
    (congrArg (fun t => @IsClosed R.lieAlgebra t O) (hT'.trans hT.symm)).mpr hclosed
  let : ProperSpace R.lieAlgebra := FiniteDimensional.proper ℝ _
  obtain ⟨Y, hY, hy⟩ := hc.exists_infDist_eq_dist hn (0 : R.lieAlgebra)
  have hsq (T : R.lieAlgebra) : R.lieAlgebraTraceQuadratic T = ‖T‖ ^ 2 :=
    real_inner_self_eq_norm_sq T
  obtain ⟨g, hg⟩ := hY
  refine ⟨g, ?_⟩
  change R.adjoint g X = Y at hg
  rw [hg]
  apply R.lie_eq_zero_of_traceQuadratic_min
  intro h
  have hm : R.adjoint h Y ∈ O := by
    refine ⟨h * g, ?_⟩
    change R.adjoint (h * g) X = R.adjoint h Y
    rw [map_mul, LinearEquiv.mul_apply, hg]
  have hle := Metric.infDist_le_dist_of_mem (x := (0 : R.lieAlgebra)) hm
  rw [hy, dist_zero_left, dist_zero_left] at hle
  rw [hsq, hsq]
  exact pow_le_pow_left₀ (norm_nonneg _) hle _

/-- If `X` commutes with `X†`, its Lie algebra centralizer is stable under `†`. -/
theorem lie_daggerLie_eq_zero_of_commutes_daggerLie {X Y : R.lieAlgebra}
    (hX : ⁅X, R.daggerLie X⁆ = 0) (hY : ⁅X, Y⁆ = 0) : ⁅X, R.daggerLie Y⁆ = 0 := by
  have hdd : R.daggerLie (R.daggerLie X) = X :=
    Subtype.ext (R.dagger.apply_apply (X : A))
  let Z : R.lieAlgebra := ⁅R.daggerLie X, Y⁆
  have hZ : ⁅X, Z⁆ = 0 := by
    change ⁅X, ⁅R.daggerLie X, Y⁆⁆ = 0
    rw [leibniz_lie, hX, hY, zero_lie, lie_zero, add_zero]
  have he := R.involutionTraceForm_bracket_adjoint (R.daggerLie X) Y Z
  have hB : involutionTraceForm R.dagger (Z : A) Z = 0 := by
    rw [hdd, hZ, ZeroMemClass.coe_zero, map_zero] at he
    exact he
  have hzero : Z = 0 := by
    by_contra hn
    exact (involutionTraceForm_self_pos R.dagger_isPositive
      (fun hv => hn (Subtype.ext hv))).ne' hB
  have hc : R.dagger (X : A) * (Y : A) = (Y : A) * R.dagger (X : A) :=
    sub_eq_zero.mp (congrArg (fun U : R.lieAlgebra => (U : A)) hzero)
  have hs := congrArg (fun U : A => R.dagger U) hc.symm
  apply Subtype.ext
  change (X : A) * R.dagger (Y : A) - R.dagger (Y : A) * (X : A) = 0
  apply sub_eq_zero.mpr
  simpa only [R.dagger.apply_mul, R.dagger.apply_apply] using hs

end Langlands.RealReductive.RealReductiveGroup
