import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedTensorGraph
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedPairingDerivative
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducingCharacterDerivative

/-! # Evaluation of the parabolic differential in the real tensor model -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear LeviTensor
open scoped TensorProduct
open private coordApply_blockDerivative_product from
  Langlands.Representation.NormalizedIntertwining.Archimedean.LeviPairingInvariance
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ
local notation "M" => (kFiniteLeviProduct π : Type)

/-- The factorwise infinitesimal action on the space of Levi coefficients. -/
def realLeviFactor (i : Fin B.length) (X : Matrix (Fin (B.size i)) (Fin (B.size i)) ℝ) :
    Module.End ℂ M :=
  (coordApply i (blockDerivativeExtension (π i) X)).restrict (p := kFiniteLeviProduct π)
    (q := kFiniteLeviProduct π) (by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨v, rfl⟩ := hx
        rw [coordApply_blockDerivative_product]
        exact Submodule.subset_span (Set.mem_range_self _)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx)

/-- The differential of the normalized, twisted coefficient on an upper block matrix. -/
def realLeviDerivative (a : Mat) : Module.End ℂ M :=
  (∑ i, ((diagBlock B a i).trace : ℂ) * (s i + (blockHalfExponent B.size i : ℂ))) •
    LinearMap.id + ∑ i, realLeviFactor π i (diagBlock B a i)

theorem realInducedEvaluation_lie {a : Mat} (ha : a.BlockTriangular B.coordinateBlock)
    (x : (realInducedPairModule π s).Space) :
    realInducedEvaluation π s ((realInducedPairModule π s).lieAction (realBlockDirection a) x) =
      realLeviDerivative π s a (realInducedEvaluation π s x) := by
  apply Subtype.ext
  change slice B s ((inducedLie π s (complexInclusion (glReal N) (realBlockDirection a)) x).val) 1 = _
  rw [realBlockDirection, complexInclusion_tmul, inducedLie, kFiniteLie_one_tmul_apply_coe,
    slice_rightDerivative_parabolic x ha (hasDerivAt_inducingCharacter_leviExpCurve s ha)]
  simp only [realLeviDerivative, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sum_apply, Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_sum,
    Module.finrank_self, Nat.cast_one, one_mul, RCLike.re_to_real]
  rfl

variable (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
local notation "V" => realInducedTensorModule π s F
local notation "c" => LinearMap.rTensor F.Space (realInducedEvaluation π s)

/-- The parabolic action on the tensor coefficient, including the full action on `F`. -/
def realTensorCoefficientDerivative (a : Mat) : Module.End ℂ (M ⊗[ℂ] F.Space) :=
  LinearMap.rTensor F.Space (realLeviDerivative π s a) +
  LinearMap.lTensor M (F.lieAction (realBlockDirection a))

def RealInducedEvaluationDerivativeStatement : Prop :=
  ∀ a : Mat, a.BlockTriangular B.coordinateBlock → ∀ x : (V).Space,
    c ((V).lieAction (realBlockDirection a) x) = realTensorCoefficientDerivative π s F a (c x)

theorem realInducedEvaluationDerivative : RealInducedEvaluationDerivativeStatement π s F := by
  intro a ha x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x y =>
    change c (tensorLieAction (realInducedPairModule π s).lieAction F.lieAction _ _) = _
    rw [tensorLieAction_tmul, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      realInducedEvaluation_lie π s ha, realTensorCoefficientDerivative, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

#check RealInducedEvaluationDerivativeStatement
end Langlands.NormalizedIntertwining.Archimedean
