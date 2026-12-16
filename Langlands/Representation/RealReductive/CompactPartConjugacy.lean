import Langlands.Representation.RealReductive.CompactCartanConjugacy
import Langlands.Representation.RealReductive.CayleyTransformCartan
import Langlands.Representation.RealReductive.AdjointFixedSpaceNearOne
import Langlands.Representation.RealReductive.IwasawaHeightFlow

/-! # Conjugacy of theta-stable Cartans from their compact parts -/
noncomputable section
set_option autoImplicit false
open LieAlgebra Set Langlands.LinearLieGroup
namespace Langlands.RealReductive.RealReductiveGroup
open private involutionTraceForm_bracket_adjoint from
  Langlands.Representation.RealReductive.CartanOrbitMinimum
open private adjoint_exp_smul_eq_self from
  Langlands.Representation.RealReductive.AdjointFixedSpaceNearOne
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- Conjugations in the maximal compact group fixing a set of Lie algebra vectors. -/
def compactFixingSet (S : Set R.lieAlgebra) : Set R.maximalCompact :=
  {k | ∀ X ∈ S, R.adjoint (k : G) X = X}

private theorem continuous_compact_adjoint_val (X : R.lieAlgebra) :
    Continuous (fun k : R.maximalCompact => ((R.adjoint (k : G) X : R.lieAlgebra) : A)) := by
  have hU : Continuous (fun k : R.maximalCompact => R.toUnits (k : G)) :=
    R.isClosedEmbedding.continuous.comp continuous_subtype_val
  simp only [R.coe_adjoint_apply]
  exact ((Units.continuous_val.comp hU).mul continuous_const).mul
    (Units.continuous_val.comp hU.inv)

theorem isCompact_compactFixingSet (S : Set R.lieAlgebra) : IsCompact (R.compactFixingSet S) := by
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  apply IsClosed.isCompact
  simp only [compactFixingSet, ofPred_forall]
  refine isClosed_iInter fun X => isClosed_iInter fun _ => ?_
  simp only [← Subtype.val_inj]
  exact isClosed_eq (R.continuous_compact_adjoint_val X) continuous_const

private theorem commute_after_fixing {S : Set R.lieAlgebra} {X : R.lieAlgebra}
    (hX : ∀ W ∈ S, ⁅W, X⁆ = 0) {k : R.maximalCompact} (hk : k ∈ R.compactFixingSet S) :
    ∀ W ∈ S, ⁅W, R.adjoint (k : G) X⁆ = 0 := by
  intro W hW
  have he := R.adjoint_lie (k : G) W X
  rw [hk W hW, hX W hW, map_zero] at he
  exact he.symm

set_option maxHeartbeats 1000000 in
/-- Two symmetric vectors centralizing a set can be made to commute by
conjugating one of them inside the compact centralizer of that set. -/
theorem exists_commuting_compact_adjoint (S : Set R.lieAlgebra) {X D : R.lieAlgebra}
    (hx : X ∈ R.pSpace) (hd : D ∈ R.pSpace)
    (hX : ∀ W ∈ S, ⁅W, X⁆ = 0) (hD : ∀ W ∈ S, ⁅W, D⁆ = 0) :
    ∃ k ∈ R.compactFixingSet S, ⁅R.adjoint (k : G) X, D⁆ = 0 := by
  let B := involutionTraceForm R.dagger
  let f (k : R.maximalCompact) := B (R.adjoint (k : G) X : A) D
  have hc : Continuous f := ((B.flip (D : A)).continuous_of_finiteDimensional).comp
    (R.continuous_compact_adjoint_val X)
  have h1 : (1 : R.maximalCompact) ∈ R.compactFixingSet S := by
    intro W _
    rw [Subgroup.coe_one, map_one]
    rfl
  obtain ⟨k, hfix, hk⟩ := (R.isCompact_compactFixingSet S).exists_isMaxOn ⟨1,h1⟩ hc.continuousOn
  let Y := R.adjoint (k : G) X
  have hY : Y ∈ R.pSpace := R.adjoint_mem_pSpace' k hx
  let Z : R.lieAlgebra := ⁅Y, D⁆
  have hZ : Z ∈ R.realKAlgebra := lie_mem_realKAlgebra_of_mem_pSpace hY hd
  have hZW (W) (hW : W ∈ S) : ⁅Z, W⁆ = 0 := by
    have hWY : ⁅W, Y⁆ = 0 := R.commute_after_fixing hX hfix W hW
    rw [← lie_skew Z W, show Z = ⁅Y,D⁆ from rfl, leibniz_lie, hWY, hD W hW, zero_lie,
      lie_zero, add_zero, neg_zero]
  let F (t : ℝ) := B (R.adjoint (R.exp (t • Z)) Y : A) D
  have hmax (t : ℝ) : F t ≤ F 0 := by
    let j : R.maximalCompact := ⟨R.exp (t • Z), R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t hZ)⟩
    have hjk : j * k ∈ R.compactFixingSet S := by
      intro W hW
      rw [Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply, hfix W hW]
      exact adjoint_exp_smul_eq_self R Z W (hZW W hW) t
    have hj : f (j * k) ≤ f k := hk hjk
    simpa only [f, F, Y, j, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply,
      zero_smul, R.exp_zero, map_one, LinearEquiv.coe_one, id_eq] using hj
  let L : R.lieAlgebra →L[ℝ] ℝ :=
    ((B.flip (D : A)).comp R.lieAlgebra.toSubmodule.subtype).toContinuousLinearMap
  have hder : HasDerivAt F (B (⁅Z, Y⁆ : R.lieAlgebra) D) 0 := by
    have he := R.hasDerivAt_adjoint_exp_smul_apply Z Y 0
    simp only [zero_smul, R.exp_zero, map_one, LinearEquiv.coe_one, id_eq] at he
    exact L.hasFDerivAt.comp_hasDerivAt 0 he
  have hcritical :=
    (show IsLocalMax F 0 from Filter.Eventually.of_forall hmax).hasDerivAt_eq_zero hder
  have hdagY : R.daggerLie Y = Y := Subtype.ext (R.mem_pSpace.mp hY)
  have hnorm : B (Z : A) Z = 0 := by
    change involutionTraceForm R.dagger (⁅Z, Y⁆ : R.lieAlgebra) D = 0 at hcritical
    rw [← lie_skew Z Y, NegMemClass.coe_neg, map_neg, LinearMap.neg_apply,
      involutionTraceForm_bracket_adjoint, hdagY, neg_eq_zero] at hcritical
    exact hcritical
  refine ⟨k,hfix,?_⟩
  by_contra hn
  exact (involutionTraceForm_self_pos R.dagger_isPositive
    (show (Z : A) ≠ 0 from fun hz => hn (Subtype.ext hz))).ne' hnorm

variable {b h : LieSubalgebra ℝ R.lieAlgebra}

private theorem commute_in_cartan (hh : R.IsCartanSubalgebra h) {X Y : R.lieAlgebra}
    (hx : X ∈ h) (hy : Y ∈ h) : ⁅X,Y⁆ = 0 := by
  let : IsLieAbelian h := R.isLieAbelian_of_isCartanSubalgebra hh
  exact congrArg (fun U : h => (U : R.lieAlgebra)) (trivial_lie_zero h h ⟨X,hx⟩ ⟨Y,hy⟩)

private theorem conj_eq_of_commuting_regular (hb : R.IsCartanSubalgebra b)
    (hh : R.IsCartanSubalgebra h) {X D : R.lieAlgebra} (hX : X ∈ R.cartanRegularElements b)
    (hD : D ∈ R.cartanRegularElements h) (k : G) (hc : ⁅R.adjoint k X, D⁆ = 0) :
    R.conjSubalgebra k b = h := by
  have hY : R.adjoint k X ∈ h := by
    change R.adjoint k X ∈ h.toSubmodule
    rw [← R.ker_ad_eq_of_mem_cartanRegularElements hh hD, LinearMap.mem_ker]
    change ⁅D, R.adjoint k X⁆ = 0
    rw [← lie_skew, hc, neg_zero]
  have hle : h ≤ R.conjSubalgebra k b := by
    intro W hW
    let e := R.adjointLie k
    refine ⟨e.symm W, ?_, e.apply_symm_apply W⟩
    change e.symm W ∈ b.toSubmodule
    rw [← R.ker_ad_eq_of_mem_cartanRegularElements hb hX, LinearMap.mem_ker]
    change ⁅X, e.symm W⁆ = 0
    apply e.injective
    change e ⁅X, e.symm W⁆ = e 0
    rw [e.map_lie, e.apply_symm_apply, map_zero]
    exact R.commute_in_cartan hh hY hW
  have h₃ := R.isCartanSubalgebra_conjSubalgebra k hb
  exact (LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hle
    ((R.finrank_cartan_eq_rank h₃).trans (R.finrank_cartan_eq_rank hh).symm).le)).symm

set_option maxHeartbeats 1200000 in
/-- A compact conjugacy of compact parts extends to the two Cartans, with
the same action on the compact part. -/
theorem exists_conjSubalgebra_eq_of_compact_parts (hb : R.IsThetaStableCartan b)
    (hh : R.IsThetaStableCartan h) (j : R.maximalCompact)
    (hj : ∀ X ∈ b, X ∈ R.realKAlgebra → R.adjoint (j : G) X ∈ h)
    (hj' : ∀ Y ∈ h, Y ∈ R.realKAlgebra → ∃ X ∈ b, R.adjoint (j : G) X = Y) :
    ∃ k : R.maximalCompact, R.conjSubalgebra (k : G) b = h ∧
      ∀ X ∈ b, X ∈ R.realKAlgebra → R.adjoint (k : G) X = R.adjoint (j : G) X := by
  obtain ⟨X,hX⟩ := R.cartanRegularElements_nonempty hb.1
  obtain ⟨D,hD⟩ := R.cartanRegularElements_nonempty hh.1
  obtain ⟨K,U,hK,hU,he⟩ := exists_cartan_compact_add_split hb ⟨X,hX.1⟩
  obtain ⟨L,V,hL,hV,he'⟩ := exists_cartan_compact_add_split hh ⟨D,hD.1⟩
  let S := {W : R.lieAlgebra | W ∈ h ∧ W ∈ R.realKAlgebra}
  have hU' : ∀ W ∈ S, ⁅W, R.adjoint (j : G) U⁆ = 0 := by
    intro W hW
    obtain ⟨Y,hY,rfl⟩ := hj' W hW.1 hW.2
    rw [← R.adjoint_lie, R.commute_in_cartan hb.1 hY U.property, map_zero]
  obtain ⟨z,hz,hc⟩ := R.exists_commuting_compact_adjoint S (R.adjoint_mem_pSpace' j hU) hV hU'
    (fun _ hW => R.commute_in_cartan hh.1 hW.1 V.property)
  have hfix : ∀ W ∈ b, W ∈ R.realKAlgebra → R.adjoint ((z * j : R.maximalCompact) : G) W =
      R.adjoint (j : G) W := by
    intro W hW hw
    rw [Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply]
    exact hz _ ⟨hj W hW hw, R.maximalCompactAdjoint_mem_realKAlgebra j hw⟩
  refine ⟨z * j, R.conj_eq_of_commuting_regular hb.1 hh.1 hX hD _ ?_, hfix⟩
  rw [← show (K : R.lieAlgebra) + U = X from congrArg Subtype.val he, map_add, hfix _ K.property hK,
    add_lie, R.commute_in_cartan hh.1 (hj _ K.property hK) hD.1, zero_add,
    ← show (L : R.lieAlgebra) + V = D from congrArg Subtype.val he', lie_add,
    Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply, hc, add_zero, ← lie_skew]
  rw [R.commute_after_fixing hU' hz L ⟨L.property,hL⟩, neg_zero]

end Langlands.RealReductive.RealReductiveGroup
