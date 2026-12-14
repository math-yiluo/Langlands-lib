import Langlands.Representation.RealReductive.CompactDirectionalPhase
import Langlands.Representation.RealReductive.RealCartanRootReflection
import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra

/-! # The root character at a compact logarithm of a rank-one wall -/
open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _


open scoped TensorProduct
open private coroot_ne_zero from Langlands.Representation.RealReductive.RealCartanInverseCayley
open private compactDirection_lie compactDirection_lie_sum from
  Langlands.Representation.RealReductive.RealCartanRootReflection
open private trace_compactDirection_cartan from
  Langlands.Representation.RealReductive.RealCartanInverseCayleyRoot
open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance

variable {t : LieSubalgebra ℝ R.lieAlgebra}

theorem compactCartanCorootGenerator_value (ht : R.IsCompactCartan t) {β : t →ₗ[ℝ] ℂ}
    (hβ : R.IsRoot t β) : β (R.compactCartanCorootGenerator β) = 2 * Complex.I := by
  apply Complex.ext
  · simp [(compactCartanRootNegation R t ht β hβ).1]
  · rw [← R.compactCartanCorootEvaluation_eq_im_generator, R.compactCartanCorootEvaluation_self ht hβ]
    norm_num

namespace RealCartanRootTriple
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "T" => P.inverseCayleyTangent (And.left hh)
local notation "Z" => rankOneRootKernel α

include hα hb in
set_option maxHeartbeats 1500000 in
theorem exp_inverseCayleyRoot_eq_one (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) :
    Complex.exp (P.inverseCayleyRoot hh.1 x) = 1 := by
  obtain ⟨z,hz,r,he⟩ := (P.mem_inverseCayleyCartan hh.1 x).mp x.property
  let W := P.positive + R.daggerLie P.positive
  let H : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (P.coroot : R.lieAlgebra)
  let S : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] W
  let X : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (x : R.lieAlgebra)
  have hH : ⁅X,H⁆ = -(2 * (r : ℂ)) • S := by
    dsimp only [X,H,S,W]
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, he, add_lie,
      lie_eq_zero_of_isCartanSubalgebra hh.1 z.property P.coroot.property, zero_add,
      smul_lie, compactDirection_lie P, P.coroot_value, smul_smul,
      ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul, mul_one]
    push_cast
    ring_nf
  have hW : ⁅(z : R.lieAlgebra), W⁆ = 0 := by
    dsimp only [W]
    rw [lie_add, P.positive_bracket, P.negative_bracket, hz, neg_zero, zero_smul, zero_smul, add_zero]
  have hS : ⁅X,S⁆ = (2 * (r : ℂ)) • H := by
    dsimp only [X,H,S]
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, he, add_lie, hW, zero_add,
      smul_lie, compactDirection_lie_sum P, smul_smul, ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul, mul_one]
    push_cast
    ring_nf
  have hY : ⁅X,H + Complex.I • S⁆ = (P.inverseCayleyRoot hh.1 x) • (H + Complex.I • S) := by
    rw [P.inverseCayleyRoot_apply hh.1 x z r he, lie_add X, lie_smul, hH, hS, smul_add,
      smul_smul, smul_smul, mul_assoc (2 * (r : ℂ)), Complex.I_mul_I, mul_neg_one,
      mul_comm Complex.I, add_comm]
  have hn : H + Complex.I • S ≠ 0 := by
    intro eq
    apply coroot_ne_zero P
    simpa [H, S, TensorProduct.smul_tmul', R.complexLieAlgebraCoefficient_tmul] using
      congrArg (R.complexLieAlgebraCoefficient Complex.reLm) eq
  have hfix : R.adjoint (b : G) W = W := by
    unfold W
    rw [map_add, show R.adjoint (b : G) P.positive = P.positive from
      (P.rankOneWallPositive hh hα hb).property,
      show R.adjoint (b : G) (R.daggerLie P.positive) = R.daggerLie P.positive from
        (P.rankOneWallNegative hh hα hb).property]
  have hfix' : R.complexAdjoint (b : G) (H + Complex.I • S) = H + Complex.I • S := by
    simp only [H, S, map_add, map_smul, R.complexAdjoint_tmul, hfix,
      R.mem_cartanSubgroup.mp b.property _ P.coroot.property]
  have hu := R.complexAdjoint_exp_apply_of_lie_eq_smul hY
  rw [hx, hfix'] at hu
  exact smul_left_injective ℂ hn (hu.symm.trans (one_smul _ _).symm)

variable (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}

include ht in
set_option maxHeartbeats 1300000 in
theorem eq_inverseCayleyRoot_of_generator (hβ : R.IsRoot k β)
    (hg : R.compactCartanCorootGenerator β = N) : β = P.inverseCayleyRoot hh.1 := by
  have hN := compactCartanCorootGenerator_value ht hβ
  rw [hg] at hN
  have hT (z : Z) : β (T z) = 0 := by
    apply Complex.ext
    · exact (compactCartanRootNegation R k ht β hβ).1 _
    have he := trace_compactDirection_cartan P hh.1 z.val
    change R.lieAlgebraTraceForm (N : R.lieAlgebra) (T z : R.lieAlgebra) = 0 at he
    rw [← hg, compactCartanCorootGenerator] at he
    change R.lieAlgebraTraceForm ((2 / R.rootPairing k β β) •
      (R.corootVector k β : R.lieAlgebra)) (T z : R.lieAlgebra) = 0 at he
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at he
    have hv := (mul_eq_zero.mp he).resolve_left
      (div_ne_zero (by norm_num) (rootPairing_self_pos R ht hβ).ne')
    rw [R.lieAlgebraTraceForm_apply] at hv
    rw [← R.isCorootVector_corootVector k (R.existsUnique_isCorootVector ht.1 β).exists (T z)]
    exact (congrArg Neg.neg hv).trans neg_zero
  ext X : 1
  obtain ⟨z,hz,r,he⟩ := (P.mem_inverseCayleyCartan hh.1 X).mp X.property
  rw [P.inverseCayleyRoot_apply hh.1 X z r he, show X = T ⟨z,hz⟩ + r • N from Subtype.ext he,
    map_add, hT, zero_add, map_smul, hN, Complex.real_smul]
  ring

set_option maxHeartbeats 1600000 in
theorem weylRate_eq_inverseCayleyRoot_or_neg (hβ : R.IsRoot k β) (j : R.compactWeylGroup k)
    (hj : discreteSeriesWeylInverse ht j N = R.compactCartanCorootGenerator β ∨
      discreteSeriesWeylInverse ht j N = -R.compactCartanCorootGenerator β) :
    discreteSeriesWeylRate ht β j = P.inverseCayleyRoot hh.1 ∨
      discreteSeriesWeylRate ht β j = -P.inverseCayleyRoot hh.1 := by
  let hg := R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht j.out
  let E := R.cartanConjLieEquiv hg
  let γ := R.cartanConjForms hg β
  have hr : R.IsRoot k γ := (R.isRoot_cartanConjForms_iff hg β).mpr hβ
  have he : R.compactCartanCorootGenerator γ = E (R.compactCartanCorootGenerator β) := by
    unfold γ E compactCartanCorootGenerator
    rw [R.rootPairing_cartanConjForms hg ht.2, R.corootVector_cartanConjForms hg ht.2, map_smul]
  rcases hj with hj | hj
  · left
    apply P.eq_inverseCayleyRoot_of_generator hh ht hr
    rw [he, ← hj]
    exact E.apply_symm_apply _
  · right
    apply neg_eq_iff_eq_neg.mp
    apply P.eq_inverseCayleyRoot_of_generator hh ht (compactCartanRootNegation R k ht γ hr).2
    rw [compactCartanCorootGenerator_neg ht, he, ← map_neg, ← hj]
    exact E.apply_symm_apply _

include hα hb in
set_option maxHeartbeats 1600000 in
/-- On either orientation the root character is trivial at the transported wall
logarithm, including every displacement along the wall. -/
theorem exp_root_weylInverse_eq_one (hβ : R.IsRoot k β) (x : k)
    (hx : R.exp (x : R.lieAlgebra) = (b : G)) (j : R.compactWeylGroup k)
    (hj : discreteSeriesWeylInverse ht j N = R.compactCartanCorootGenerator β ∨
      discreteSeriesWeylInverse ht j N = -R.compactCartanCorootGenerator β) (z : Z) :
    Complex.exp (β (discreteSeriesWeylInverse ht j (x + T z))) = 1 := by
  change Complex.exp (discreteSeriesWeylRate ht β j (x + T z)) = 1
  have hz : P.inverseCayleyRoot hh.1 (T z) = 0 := by
    rw [P.inverseCayleyRoot_apply hh.1 (T z) z.val 0 (by rw [zero_smul, add_zero]; rfl)]
    simp
  have he := P.exp_inverseCayleyRoot_eq_one hh hα hb x hx
  rcases P.weylRate_eq_inverseCayleyRoot_or_neg hh ht hβ j hj with h | h <;>
    simp [h, hz, he, Complex.exp_neg]

end RealCartanRootTriple

open private symmetric_prod_rho from Langlands.Representation.RealReductive.CompactWallSymmetricDenominator

/-- The denominator at a compact logarithm with the vanishing factor removed.
The half sum still includes the root indexing that factor. -/
def compactWallResidualDenominator (S : Finset (t →ₗ[ℝ] ℂ)) (β : t →ₗ[ℝ] ℂ) (x : t) : ℂ :=
  Complex.exp (rho ((insert β S : Finset _) : Set _) x) * ∏ γ ∈ S, (1 - Complex.exp (-(γ x)))

variable {S : Finset (t →ₗ[ℝ] ℂ)} {β : t →ₗ[ℝ] ℂ}

set_option maxHeartbeats 1300000 in
theorem compactDirectionalPhase_eq_residual (ht : R.IsCompactCartan t)
    (hβ : R.IsRoot t β) (hs : β ∉ S) (x : t) (hx : Complex.exp (β x) = 1) :
    compactDirectionalPhase (insert β S) x (R.compactCartanCorootGenerator β) =
      (‖compactWallResidualDenominator S β x‖ : ℂ) / compactWallResidualDenominator S β x := by
  let Y := R.compactCartanCorootGenerator β
  let D := compactWallResidualDenominator S β
  let f (s : ℝ) := 1 - Complex.exp (-(β (x + s • Y)))
  have he (s : ℝ) : schmidSymmetricDenominator (insert β S) (fun γ => γ (x + s • Y)) =
      f s * D (x + s • Y) := by
    rw [symmetric_prod_rho, Finset.prod_insert hs, mul_left_comm]
    rfl
  have hy : β Y = 2 * Complex.I := compactCartanCorootGenerator_value ht hβ
  have hf : HasDerivAt f (2 * Complex.I) 0 := by
    have hl := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const (β Y)).const_add (β x)).neg.cexp
    simpa [f, Complex.real_smul, Complex.exp_neg, hx, hy] using hl.const_sub (1 : ℂ)
  have hd : DifferentiableAt ℝ (fun s : ℝ => D (x + s • Y)) 0 := by
    unfold D compactWallResidualDenominator
    simp only [map_add, map_smul]
    fun_prop
  have hder : deriv (fun s : ℝ => schmidSymmetricDenominator (insert β S)
      (fun γ => γ (x + s • Y))) 0 = 2 * Complex.I * D x := by
    simp_rw [he]
    have hz : f 0 = 0 := by simp [f, Complex.exp_neg, hx]
    simpa only [hz, zero_smul, add_zero, zero_mul] using! (hf.mul hd.hasDerivAt).deriv
  unfold compactDirectionalPhase
  rw [hder]
  change Complex.I * (‖2 * Complex.I * D x‖ : ℂ) / (2 * Complex.I * D x) = (‖D x‖ : ℂ) / D x
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.ofReal_mul]
  push_cast
  rw [mul_left_comm, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]

end RealReductiveGroup
end Langlands.RealReductive
