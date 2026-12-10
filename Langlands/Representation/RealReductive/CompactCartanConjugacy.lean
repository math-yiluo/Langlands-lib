import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.CartanOrbitMinimum
import Langlands.Representation.RealReductive.CartanThetaConjugacy
import Langlands.Representation.RealReductive.CartanRegularLieAlgebra
import Langlands.Representation.RealReductive.CartanDimension
import Langlands.Representation.RealReductive.CompactCartan
import Langlands.Representation.RealReductive.Pair

/-! # Conjugacy of compact Cartan subalgebras -/

noncomputable section

set_option autoImplicit false

open LieAlgebra Set
open Langlands.LinearLieGroup

namespace Langlands.RealReductive.RealReductiveGroup

open private involutionTraceForm_bracket_adjoint from
  Langlands.Representation.RealReductive.CartanOrbitMinimum

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

/-- Two compact Cartan subalgebras are conjugate by an element of the maximal compact
subgroup. -/
theorem exists_conjSubalgebra_eq_of_isCompactCartan {𝔱₁ 𝔱₂ : LieSubalgebra ℝ R.lieAlgebra}
    (h₁ : R.IsCompactCartan 𝔱₁) (h₂ : R.IsCompactCartan 𝔱₂) :
    ∃ k : R.maximalCompact, R.conjSubalgebra (k : G) 𝔱₁ = 𝔱₂ := by
  obtain ⟨X, hX⟩ := R.cartanRegularElements_nonempty h₁.1
  obtain ⟨D, hD⟩ := R.cartanRegularElements_nonempty h₂.1
  let B := involutionTraceForm R.dagger
  let f (k : R.maximalCompact) := B (R.adjoint (k : G) X : A) D
  have hc : Continuous f := by
    have hU : Continuous (fun k : R.maximalCompact => R.toUnits (k : G)) :=
      R.isClosedEmbedding.continuous.comp continuous_subtype_val
    have hco : Continuous (fun k : R.maximalCompact =>
        ((R.adjoint (k : G) X : R.lieAlgebra) : A)) := by
      simp only [R.coe_adjoint_apply]
      exact ((Units.continuous_val.comp hU).mul continuous_const).mul
        (Units.continuous_val.comp hU.inv)
    exact ((B.flip (D : A)).continuous_of_finiteDimensional).comp hco
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set R.maximalCompact).Nonempty) hc.continuousOn
  let Y := R.adjoint (k : G) X
  have hY : Y ∈ R.realKAlgebra := R.maximalCompactAdjoint_mem_realKAlgebra k (h₁.2 hX.1)
  let Z : R.lieAlgebra := ⁅Y, D⁆
  have hZ : Z ∈ R.realKAlgebra := R.realKAlgebra.lie_mem hY (h₂.2 hD.1)
  let F (t : ℝ) := B (R.adjoint (R.exp (t • Z)) Y : A) D
  have hmax (t : ℝ) : F t ≤ F 0 := by
    let j : R.maximalCompact :=
      ⟨R.exp (t • Z), R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t hZ)⟩
    have hj : f (j * k) ≤ f k := hk (mem_univ (j * k))
    simpa only [f, F, Y, j, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply,
      zero_smul, R.exp_zero, map_one, LinearEquiv.coe_one, id_eq] using hj
  let L : R.lieAlgebra →L[ℝ] ℝ :=
    ((B.flip (D : A)).comp R.lieAlgebra.toSubmodule.subtype).toContinuousLinearMap
  have hder : HasDerivAt F (B (⁅Z, Y⁆ : R.lieAlgebra) D) 0 := by
    have hd := R.hasDerivAt_adjoint_exp_smul_apply Z Y 0
    simp only [zero_smul, R.exp_zero, map_one, LinearEquiv.coe_one, id_eq] at hd
    exact L.hasFDerivAt.comp_hasDerivAt 0 hd
  have hcritical :=
    (show IsLocalMax F 0 from Filter.Eventually.of_forall hmax).hasDerivAt_eq_zero hder
  have hdagY : R.daggerLie Y = -Y := Subtype.ext (R.mem_realKAlgebra.mp hY)
  have hnorm : B (Z : A) Z = 0 := by
    change involutionTraceForm R.dagger (⁅Z, Y⁆ : R.lieAlgebra) D = 0 at hcritical
    rw [← lie_skew Z Y, NegMemClass.coe_neg, map_neg, LinearMap.neg_apply,
      involutionTraceForm_bracket_adjoint, hdagY, neg_lie, NegMemClass.coe_neg,
      map_neg, neg_neg] at hcritical
    exact hcritical
  have hcomm : ⁅Y, D⁆ = 0 := by
    by_contra hn
    have hpos := involutionTraceForm_self_pos R.dagger_isPositive
      (show (Z : A) ≠ 0 from fun hz => hn (Subtype.ext hz))
    exact hpos.ne' hnorm
  have hY₂ : Y ∈ 𝔱₂ := by
    change Y ∈ 𝔱₂.toSubmodule
    rw [← R.ker_ad_eq_of_mem_cartanRegularElements h₂.1 hD, LinearMap.mem_ker]
    change ⁅D, Y⁆ = 0
    rw [← lie_skew D Y, hcomm, neg_zero]
  have hle : 𝔱₂ ≤ R.conjSubalgebra (k : G) 𝔱₁ := by
    intro W hW
    let : IsLieAbelian 𝔱₂ := R.isLieAbelian_of_isCartanSubalgebra h₂.1
    have hw : ⁅Y, W⁆ = 0 := congrArg (fun U : 𝔱₂ => (U : R.lieAlgebra))
      (trivial_lie_zero 𝔱₂ 𝔱₂ ⟨Y, hY₂⟩ ⟨W, hW⟩)
    let e := R.adjointLie (k : G)
    refine ⟨e.symm W, ?_, e.apply_symm_apply W⟩
    change e.symm W ∈ 𝔱₁.toSubmodule
    rw [← R.ker_ad_eq_of_mem_cartanRegularElements h₁.1 hX, LinearMap.mem_ker]
    change ⁅X, e.symm W⁆ = 0
    apply e.injective
    change e ⁅X, e.symm W⁆ = e 0
    rw [e.map_lie, e.apply_symm_apply, map_zero]
    exact hw
  have h₃ := R.isCartanSubalgebra_conjSubalgebra (k : G) h₁.1
  refine ⟨k, (LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hle ?_)).symm⟩
  exact ((R.finrank_cartan_eq_rank h₃).trans (R.finrank_cartan_eq_rank h₂.1).symm).le

end Langlands.RealReductive.RealReductiveGroup
