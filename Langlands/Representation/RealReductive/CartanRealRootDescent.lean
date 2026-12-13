import Langlands.Representation.RealReductive.InnerCartanTransport
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanRootRegularity
import Langlands.Representation.RealReductive.RealCartanInverseCayleySplit

/-! # Descent along real roots to a compact Cartan -/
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
variable {𝔱 𝔟 : LieSubalgebra ℝ R.lieAlgebra}

/-- The compact elements of a real Cartan on which no root vanishes. -/
def compactRegularDirections (𝔱 : LieSubalgebra ℝ R.lieAlgebra) : Set 𝔱 :=
  {X | (X : R.lieAlgebra) ∈ R.realKAlgebra ∧ R.IsRegularElement 𝔱 X}

theorem compactRegularDirections_nonempty (h𝔱 : R.IsThetaStableCartan 𝔱)
    (hr : ¬ ∃ α, R.IsRealCartanRoot 𝔱 α) : (R.compactRegularDirections 𝔱).Nonempty := by
  let I := {α : 𝔱 →ₗ[ℝ] ℂ | R.IsCartanRoot 𝔱 α}
  let : Finite I := (finite_cartanRoots h𝔱.1).to_subtype
  let V := R.realKAlgebra.toSubmodule.comap 𝔱.toSubmodule.subtype
  let a (α : I) := Complex.imLm.comp α.val
  have hne (α : I) : ∃ X ∈ V, a α X ≠ 0 := by
    obtain ⟨Y, hY⟩ : ∃ Y : 𝔱, (α.val Y).im ≠ 0 := by
      by_contra! h
      exact hr ⟨α, α.2, h⟩
    obtain ⟨K, D, hK, hD, rfl⟩ := exists_cartan_compact_add_split h𝔱 Y
    refine ⟨K, hK, ?_⟩
    rw [map_add, Complex.add_im, cartanRoot_im_eq_zero_of_mem_pSpace h𝔱 α.2 D hD,
      add_zero] at hY
    exact hY
  obtain ⟨X, hX, hReg⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists V a hne
  refine ⟨X, hX, fun α hα he => hReg ⟨α, hα⟩ ?_⟩
  change (α X).im = 0
  rw [he, Complex.zero_im]

/-- In the presence of a compact Cartan, a regular compact direction
forces the entire Cartan to be compact. -/
theorem isCompactCartan_of_compactRegularDirections (h₁ : R.IsCartanSubalgebra 𝔱)
    (h₂ : R.IsCompactCartan 𝔟) (h : (R.compactRegularDirections 𝔱).Nonempty) :
    R.IsCompactCartan 𝔱 := by
  obtain ⟨X₀, hK, hreg⟩ := h
  let X : R.lieAlgebra := X₀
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
  have hY : Y ∈ R.realKAlgebra := R.maximalCompactAdjoint_mem_realKAlgebra k hK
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
  have hY₂ : Y ∈ 𝔟 := by
    change Y ∈ 𝔟.toSubmodule
    rw [← R.ker_ad_eq_of_mem_cartanRegularElements h₂.1 hD, LinearMap.mem_ker]
    change ⁅D, Y⁆ = 0
    rw [← lie_skew D Y, hcomm, neg_zero]
  have hle : 𝔟 ≤ R.conjSubalgebra (k : G) 𝔱 := by
    intro W hW
    let : IsLieAbelian 𝔟 := R.isLieAbelian_of_isCartanSubalgebra h₂.1
    have hw : ⁅Y, W⁆ = 0 := congrArg (fun U : 𝔟 => (U : R.lieAlgebra))
      (trivial_lie_zero 𝔟 𝔟 ⟨Y, hY₂⟩ ⟨W, hW⟩)
    let e := R.adjointLie (k : G)
    refine ⟨e.symm W, ?_, e.apply_symm_apply W⟩
    change e.symm W ∈ 𝔱.toSubmodule
    rw [← R.ker_ad_eq_of_isRegularElement h₁ hreg, LinearMap.mem_ker]
    change ⁅X, e.symm W⁆ = 0
    apply e.injective
    change e ⁅X, e.symm W⁆ = e 0
    rw [e.map_lie, e.apply_symm_apply, map_zero]
    exact hw
  have h₃ := R.isCartanSubalgebra_conjSubalgebra (k : G) h₁
  have he : R.conjSubalgebra (k : G) 𝔱 = 𝔟 := by
    refine (LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hle ?_)).symm
    exact ((R.finrank_cartan_eq_rank h₃).trans (R.finrank_cartan_eq_rank h₂.1).symm).le
  refine ⟨h₁, fun W hW => ?_⟩
  have hW' : R.adjoint (k : G) W ∈ 𝔟 := he ▸ (show R.adjoint (k : G) W ∈
    R.conjSubalgebra (k : G) 𝔱 from ⟨W, hW, rfl⟩)
  have hW'' := R.maximalCompactAdjoint_mem_realKAlgebra k⁻¹ (h₂.2 hW')
  change R.adjoint (k : G)⁻¹ (R.adjoint (k : G) W) ∈ R.realKAlgebra at hW''
  rwa [R.adjoint_inv_adjoint] at hW''

theorem exists_realCartanRoot_of_not_compact (h𝔟 : R.IsCompactCartan 𝔟)
    (h𝔱 : R.IsThetaStableCartan 𝔱) (hn : ¬ R.IsCompactCartan 𝔱) :
    ∃ α, R.IsRealCartanRoot 𝔱 α := by
  by_contra h
  exact hn (R.isCompactCartan_of_compactRegularDirections h𝔱.1 h𝔟
    (R.compactRegularDirections_nonempty h𝔱 h))

/-- Every theta-stable Cartan receives the parameter and weight transport
from the specified compact Cartan. -/
theorem exists_cartanWeightTransport (hR : R.IsInnerType)
    (h𝔟 : R.IsCompactCartan 𝔟) {Δ : Set (𝔟 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔟 Δ)
    (h𝔱 : R.IsThetaStableCartan 𝔱) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ τ, R.IsCartanWeightTransport h𝔟 hΔ h𝔱.1 d τ := by
  induction 𝔱 using WellFounded.induction (measure (fun h : LieSubalgebra ℝ R.lieAlgebra =>
      Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace))).wf with
  | h t ih =>
    by_cases hc : R.IsCompactCartan t
    · exact R.exists_cartanWeightTransport_of_compact hR h𝔟 hΔ hc d
    obtain ⟨α, hα⟩ := R.exists_realCartanRoot_of_not_compact h𝔟 h𝔱 hc
    obtain ⟨P⟩ := R.nonempty_realCartanRootTriple h𝔱 hα
    obtain ⟨τ, hτ⟩ := ih (P.inverseCayleyCartan h𝔱.1)
      (Nat.lt_of_succ_le (P.finrank_inverseCayleyCartan_splitPart h𝔱).le)
      (P.isThetaStableCartan_inverseCayleyCartan h𝔱)
    exact ⟨_, R.isCartanWeightTransport_inverseCayley h𝔟 hΔ h𝔱.1 P hτ⟩

end Langlands.RealReductive.RealReductiveGroup
