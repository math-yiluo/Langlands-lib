import Langlands.Representation.RealReductive.RealCartanRankOneFixed
import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.CartanRootAction
import Langlands.Representation.RealReductive.CartanRegularFactors
import Langlands.Representation.RealReductive.RealCartanInverseCayleySplit

noncomputable section

set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

open scoped TensorProduct
open private isCartanRoot_neg from Langlands.Representation.RealReductive.CartanPositiveSystemExists

variable {R} {α β : 𝔱 →ₗ[ℝ] ℂ} {k : R.cartanSubgroup 𝔱}

/-- A real root whose root line is fixed at the specified Cartan element. -/
def IsFixedRealRoot (k : R.cartanSubgroup 𝔱) (α : 𝔱 →ₗ[ℝ] ℂ) : Prop :=
  R.IsRealCartanRoot 𝔱 α ∧ R.cartanRootCharacter 𝔱 α k = 1

theorem IsFixedRealRoot.neg (ha : R.IsFixedRealRoot k α) (ht : R.IsThetaStableCartan 𝔱) :
    R.IsFixedRealRoot k (-α) := by
  refine ⟨⟨isCartanRoot_neg ht ha.1.1, fun X => by simp [ha.1.2]⟩, ?_⟩
  rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan ht), ha.2, inv_one]

namespace RealCartanRootTriple

private theorem lowering_ne_zero (P : R.RealCartanRootTriple 𝔱 α)
    (Q : R.RealCartanRootTriple 𝔱 β) (h : 0 < (β P.coroot).re) :
    ⁅R.daggerLie P.positive, Q.positive⁆ ≠ 0 := by
  have hQ : Q.positive ≠ 0 := by
    intro e
    have hb := Q.bracket
    rw [e, zero_lie] at hb
    have hz : Q.coroot = 0 := Subtype.ext hb.symm
    simpa [hz] using Q.coroot_value
  intro he
  have hp := mul_pos h (R.lieAlgebraTraceForm_daggerLie_pos hQ)
  have heq : ⁅(P.coroot : R.lieAlgebra), Q.positive⁆ =
      -⁅R.daggerLie P.positive, ⁅P.positive, Q.positive⁆⁆ := by
    have hh := leibniz_lie P.positive (R.daggerLie P.positive) Q.positive
    rw [he, lie_zero, P.bracket] at hh
    exact eq_neg_of_add_eq_zero_left hh.symm
  rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, ← Q.positive_bracket, heq,
    map_neg, LinearMap.neg_apply, R.lieAlgebraTraceForm_lie_left, neg_neg,
    ← lie_skew (R.daggerLie P.positive), ← R.daggerLie_lie, map_neg] at hp
  have hn : 0 ≤ R.lieAlgebraTraceForm ⁅P.positive, Q.positive⁆
      (R.daggerLie ⁅P.positive, Q.positive⁆) := by
    by_cases hz : ⁅P.positive, Q.positive⁆ = 0
    · simp [hz]
    exact (R.lieAlgebraTraceForm_daggerLie_pos hz).le
  exact (neg_nonpos.mpr hn).not_gt hp

end RealCartanRootTriple

open RealCartanRootTriple
open private tmul_one_positive_mem_rootSpace tmul_one_negative_mem_rootSpace tmul_one_ne_zero from
  Langlands.Representation.RealReductive.RealCartanRankOneFixed

theorem IsFixedRealRoot.sub_of_pos (hb : R.IsFixedRealRoot k β) (ha : R.IsFixedRealRoot k α)
    (ht : R.IsThetaStableCartan 𝔱) (hne : β ≠ α) (P : R.RealCartanRootTriple 𝔱 α)
    (hp : 0 < (β P.coroot).re) : R.IsFixedRealRoot k (β - α) := by
  obtain ⟨Q⟩ := R.nonempty_realCartanRootTriple ht hb.1
  have hn := ha.neg ht
  have hX := tmul_one_negative_mem_rootSpace P ha.1
  have hY := tmul_one_positive_mem_rootSpace Q hb.1
  let X := (1 : ℂ) ⊗ₜ[ℝ] R.daggerLie P.positive
  let Y := (1 : ℂ) ⊗ₜ[ℝ] Q.positive
  have hZ : ⁅X, Y⁆ ∈ R.cartanRootSpace 𝔱 (β - α) := by
    rw [sub_eq_add_neg, add_comm]
    exact R.lie_mem_cartanRootSpace_add hX hY
  have hz : ⁅X, Y⁆ ≠ 0 := by
    unfold X Y
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    exact tmul_one_ne_zero (lowering_ne_zero P Q hp)
  have hr : R.IsCartanRoot 𝔱 (β - α) :=
    ⟨sub_ne_zero.mpr hne, (R.cartanRootSpace 𝔱 _).ne_bot_iff.mpr ⟨_, hZ, hz⟩⟩
  refine ⟨⟨hr, fun Z => by simp [ha.1.2, hb.1.2]⟩, Units.ext ?_⟩
  have he := complexAdjoint_eq_rootCharacter_smul ht hr k hZ
  change X ∈ R.cartanRootSpace 𝔱 (-α) at hX
  change Y ∈ R.cartanRootSpace 𝔱 β at hY
  rw [(R.complexAdjoint ((k : R.zeroGroup) : G)).map_lie, complexAdjoint_eq_rootCharacter_smul ht hn.1.1 k hX,
    complexAdjoint_eq_rootCharacter_smul ht hb.1.1 k hY, hn.2, hb.2,
    Units.val_one, one_smul, one_smul] at he
  exact smul_left_injective ℂ hz (he.symm.trans (one_smul ℂ _).symm)

theorem IsFixedRealRoot.ne_zero_of_regular (ha : R.IsFixedRealRoot k α)
    (hr : R.IsConnectedRealPoints) (ht : R.IsThetaStableCartan 𝔱) (h₀ : R.zeroGroup = ⊤)
    (X : 𝔱) (hx : R.IsRegular (((k : R.zeroGroup) : G) * R.exp X)) : (α X).re ≠ 0 := by
  intro he
  have hz : α X = 0 := Complex.ext he (ha.1.2 X)
  have hm : (X : R.lieAlgebra) ∈ R.lieZeroGroup :=
    (R.mem_lieZeroGroup_iff_exp _).mpr (by rw [h₀]; trivial)
  let y := cartanExponential ht (Multiplicative.ofAdd ⟨X, X.property, hm⟩)
  have hy := cartanRootCharacter_eq_exp_of_coe_eq_exp ht ha.1.1 X y rfl
  apply cartanRootCharacter_ne_one_of_regular hr ht ha.1.1 (k*y) hx
  rw [map_mul, ha.2, one_mul, hy, hz, Complex.exp_zero]

end Langlands.RealReductive.RealReductiveGroup
