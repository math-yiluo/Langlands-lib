import Langlands.Global.HermitianPlaceProjector
import Langlands.Global.SimilitudeCofiniteIntegralConjugacy

/-! # A unit of the finite adelic order factoring the twist off a finite set -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Filter Module
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel
open FiniteAlgebraAdelicCoordinates

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "V" => FinitePlace ℚ
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] B)
local notation "F[" v "]" => FiniteCompletion ℚ v
local notation "D[" v "]" => (F[v] ⊗[ℚ] B)

/-- Both the factor and its inverse belong to the order. The factorization is
required only on the complement of the indicated places. -/
structure IsIntegralFrameFactor (σ : AlgebraInvolution ℚ B) (a : B) (Λ : Subring B)
    (S : Finset V) (g : Bfˣ) : Prop where
  integral : g.val ∈ finiteAdelicOrder Λ
  integralInv : (↑g⁻¹ : Bf) ∈ finiteAdelicOrder Λ
  factor : (1 - framePlaceProjector S) • (σ.baseChange Af g.val * g.val) =
    (1 - framePlaceProjector S) • ((1 : Af) ⊗ₜ[ℚ] a)

private theorem patch_integral_factor (σ : AlgebraInvolution ℚ B) (a : B) (Λ : Subring B)
    {m : ℕ} (b : Basis (Fin m) ℚ B)
    (hb : Submodule.span ℤ (Set.range b) = Λ.toAddSubgroup.toIntSubmodule)
    (S : Finset V) (g : ∀ v : V, D[v]ˣ)
    (hg : ∀ v, (g v).val ∈ localCompletedOrder Λ v)
    (hi : ∀ v, (↑(g v)⁻¹ : D[v]) ∈ localCompletedOrder Λ v)
    (hf : ∀ v ∉ S, σ.baseChange (F[v]) (g v).val * (g v).val = (1 : F[v]) ⊗ₜ[ℚ] a) :
    ∃ w : Bfˣ, IsIntegralFrameFactor σ a Λ S w := by
  have h₁ : EventuallyIntegral b (fun v => (g v).val) :=
    Eventually.of_forall fun v => (mem_localCompletedOrder hb v _).mp (hg v)
  have h₂ : EventuallyIntegral b (fun v => ((g v)⁻¹).val) :=
    Eventually.of_forall fun v => (mem_localCompletedOrder hb v _).mp (hi v)
  let w := unitsOfCoordinates b g h₁ h₂
  have he (v : V) : changeCoefficients (finiteEvaluation v) w.val = (g v).val :=
    congrArg Units.val (unitsOfCoordinates_eval b g h₁ h₂ v)
  have he' (v : V) : changeCoefficients (finiteEvaluation v) (↑w⁻¹ : Bf) = (↑(g v)⁻¹ : D[v]) :=
    congrArg (fun u : D[v]ˣ => (↑u⁻¹ : D[v])) (unitsOfCoordinates_eval b g h₁ h₂ v)
  refine ⟨w, (mem_finiteAdelicOrder_iff_local hb _).mpr (fun v => by rw [he]; exact hg v),
    (mem_finiteAdelicOrder_iff_local hb _).mpr (fun v => by rw [he']; exact hi v), ?_⟩
  apply ext_evalTensor b
  intro v
  let l := changeCoefficients (A := B) (finiteEvaluation v)
  change l ((1 - framePlaceProjector S) • (σ.baseChange Af w.val * w.val)) =
    l ((1 - framePlaceProjector S) • ((1 : Af) ⊗ₜ[ℚ] a))
  dsimp only [l]
  simp only [Algebra.smul_def, _root_.map_mul, changeCoefficients_scalar, _root_.map_sub,
    _root_.map_one, framePlaceProjector_eval, σ.changeCoefficients_involution, he,
    changeCoefficients_tmul]
  split
  · simp [← Algebra.TensorProduct.one_def]
  · rename_i hv
    rw [hf v hv]

/-- Outside a fixed finite exceptional set the rational factorization can be
realized by a unit of the completed order, with any larger exceptional set. -/
theorem exists_integralFrameFactor [IsSimpleRing B] (σ : AlgebraInvolution ℚ B)
    (hσ : σ.IsSecondKind) (a : Bˣ) (ha : σ a.val = a.val) (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∃ S : Finset V, ∀ T : Finset V, S ⊆ T → ∃ w : Bfˣ, IsIntegralFrameFactor σ a.val Λ T w := by
  obtain ⟨b,hb⟩ := exists_order_basis_span Λ hfg hspan
  have ht := σ.eventually_exists_integralTwistFactor hσ a ha Λ hfg hspan
  let S := (eventually_cofinite.mp ht).toFinset
  refine ⟨S, fun T hST => ?_⟩
  have hex (v : V) : ∃ g : D[v]ˣ, g.val ∈ localCompletedOrder Λ v ∧
      (↑g⁻¹ : D[v]) ∈ localCompletedOrder Λ v ∧
      (v ∉ T → σ.baseChange (F[v]) g.val * g.val = (1 : F[v]) ⊗ₜ[ℚ] a.val) := by
    by_cases hv : v ∈ T
    · exact ⟨1,(localCompletedOrder Λ v).one_mem,by simp,fun h => (h hv).elim⟩
    · have hvs : v ∉ S := fun h => hv (hST h)
      simp only [S,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] at hvs
      obtain ⟨g,hg,hi,hf⟩ := hvs
      exact ⟨g,hg,hi,fun _ => hf⟩
  choose g hg hi hf using hex
  exact patch_integral_factor σ a.val Λ b hb T g hg hi hf

end Langlands.Global.WeilSiegel
