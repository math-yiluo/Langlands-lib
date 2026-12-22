import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularEvaluation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylMoment

/-! # Reconstruction of regular evaluations from shifted moments -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Analysis.Meromorphic Module

universe u v b a

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {V : Type a} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {U₀ U : Set P.ComplexDual} {x : P.ComplexDual} {j : ℕ}

local notation "K" => R.maximalCompact
local notation "I" => P.normalizedInductionSmooth σ
local notation "δ" => P.determinantShift j
local notation "E" => P.nilradicalCoeffSpace j

private theorem translate_apply (ν : P.ComplexDual) (g : G) (F : I ν) (y : G) :
    (Ind P σ ν g F).val y = F.val (g⁻¹ * y) := rfl

private theorem lift_conjugate (ν : P.ComplexDual) (e : E) (H : I x) (g : G) :
    Ind P σ (ν + δ) g (momentLift σ ν e (Ind P σ ν g⁻¹ (flatTransport σ x ν H))) =
      flatTransport σ (x + δ) (ν + δ)
        (Ind P σ (x + δ) g (momentLift σ x e (Ind P σ x g⁻¹ H))) := by
  apply ext_compact
  intro k
  rw [flatTransport_compact]
  simp only [translate_apply, momentLift, LinearMap.comp_apply, LinearEquiv.coe_coe,
    flatTransport_apply, momentMul_apply, inv_inv, mul_inv_cancel_left,
    show ν - (ν + δ) = -δ by abel, show x - (x + δ) = -δ by abel]
  rw [← flatTransport_apply, flatTransport_compact]

private theorem lift_compact_translate (ν : P.ComplexDual) (e : E) (H : I ν) (k : K) :
    momentLift σ ν e (Ind P σ ν (k : G)⁻¹ H) =
      Ind P σ (ν + δ) (k : G)⁻¹
        (momentLift σ ν ((P.isTranslationSpace_nilradicalCoeffSpace j).op k e) H) := by
  apply ext_compact
  intro l
  rw [momentLift_compact, translate_apply, translate_apply, inv_inv,
    ← Subgroup.coe_mul, momentLift_compact]
  change e.val l • H.val _ = e.val ((k : G)⁻¹ * ((k : G) * (l : G))) • H.val _
  rw [inv_mul_cancel_left]

private def liftCoeff (ν : P.ComplexDual) (j : ℕ) (H : I ν) :
    P.nilradicalCoeffSpace j →ₗ[ℂ] I (ν + P.determinantShift j) where
  toFun e := momentLift σ ν e H
  map_add' e f := by
    apply ext_compact
    intro k
    change (momentLift σ ν (e + f) H).val k =
      (momentLift σ ν e H).val k + (momentLift σ ν f H).val k
    rw [momentLift_compact, momentLift_compact, momentLift_compact]
    exact add_smul _ _ _
  map_smul' c e := by
    apply ext_compact
    intro k
    change (momentLift σ ν (c • e) H).val k = c • (momentLift σ ν e H).val k
    rw [momentLift_compact, momentLift_compact]
    exact mul_smul _ _ _

variable {hσ : σ.IsUnitary}

/-- Precomposition with a determinant lift removes the parameter shift from the input. -/
theorem RegularEvaluation.lift {L : ∀ ν, I (ν + δ) →ₗ[ℂ] V}
    (h : RegularEvaluation hσ (· + δ) U L) (e : E) :
    RegularEvaluation hσ id U (fun ν => (L ν).comp (momentLift σ ν e)) := by
  refine h.precomp _ (fun ν => continuous_momentLift σ ν hσ e) ?_ ?_
  · intro y H g
    refine ⟨_, .flat (Ind P σ (y + δ) g (momentLift σ y e (Ind P σ y g⁻¹ H))), ?_⟩
    intro ν
    dsimp only [id]
    rw [← lift_conjugate, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply]
  intro y H
  let B := Module.finBasis ℂ ↥E
  let op := P.isTranslationSpace_nilradicalCoeffSpace j
  let c : Fin (finrank ℂ ↥E) → C(K, ℂ) := fun i =>
    ⟨fun k => B.coord i (op.op k e), (B.coord i).continuous_of_finiteDimensional.comp
      ((op.continuous_op_apply e).comp continuous_subtype_val)⟩
  refine ⟨_, c, _, fun i => .flat (momentLift σ y (B i) H), ?_⟩
  intro ν k
  dsimp only [id]
  rw [lift_compact_translate, momentLift_flatTransport]
  let A := (Ind P σ (ν + δ) (k : G)⁻¹).comp
    ((flatTransport σ (y + δ) (ν + δ)).toLinearMap.comp (liftCoeff y j H))
  have he := congrArg A (B.sum_repr (op.op k e))
  rw [map_sum] at he
  refine he.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact map_smul A _ _

/-- Evaluations agreeing with regular ones after clearing one entire denominator. -/
abbrev meromorphicEvaluations (hσ : σ.IsUnitary) (p : P.ComplexDual → P.ComplexDual)
    (U₀ U : Set P.ComplexDual) (V : Type a) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  entireSaturation (entireStable_extendibleEvaluations hσ p U₀ U V)

theorem lift_mem_meromorphicEvaluations {L : ∀ ν, I (ν + δ) →ₗ[ℂ] V}
    (hL : L ∈ meromorphicEvaluations hσ (· + δ) U₀ U V) (e : E) :
    (fun ν => (L ν).comp (momentLift σ ν e)) ∈ meromorphicEvaluations hσ id U₀ U V := by
  obtain ⟨d, hd, hd₀, M, hM, he⟩ := hL
  refine ⟨d, hd, hd₀, _, hM.lift e, fun ν hν => ?_⟩
  exact congrArg (fun A => LinearMap.comp A (momentLift σ ν e)) (he hν)

/-- A finite partition on the compact subgroup recovers meromorphic evaluations
from meromorphic moments at the shifted parameter. -/
theorem mem_meromorphicEvaluations_of_moments {L : ∀ ν, I ν →ₗ[ℂ] V}
    (h : ∀ e : E, (fun ν => (L ν).comp (momentMul σ ν e)) ∈
      meromorphicEvaluations hσ (· + δ) U₀ U V) :
    L ∈ meromorphicEvaluations hσ id U₀ U V := by
  let B := Module.finBasis ℂ ↥E
  obtain ⟨f, hf⟩ := P.exists_coeff_partition j B
  let A := fun i ν => ((L ν).comp (momentMul σ ν (B i))).comp (momentLift σ ν (f i))
  have he : L = ∑ i, A i := by
    funext ν
    apply LinearMap.ext
    intro F
    rw [Finset.sum_apply, LinearMap.sum_apply]
    exact (congrArg (L ν) (sum_momentMul_momentLift σ ν hf F)).symm.trans (map_sum _ _ _)
  rw [he]
  exact Submodule.sum_mem _ fun i _ => lift_mem_meromorphicEvaluations (h (B i)) (f i)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
