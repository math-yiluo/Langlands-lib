import Langlands.Global.GeneralLinearResidualCoefficientIntegral
import Langlands.Automorphic.GeneralLinearCuspidalDatumAveragedSlices
import Langlands.Representation.TensorProduct.ProductFunctionEvaluation

/-! # From blockwise compact tests to products of cuspidal coefficients -/
noncomputable section
open NumberField MeasureTheory Filter
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Langlands.Global.GeneralLinearResidual
open Automorphic Automorphic.DiscreteHeckeIsolation Langlands.CompactRepresentativeWeights
open Langlands.Analysis Langlands.FiniteVectors
open CuspidalPairPoles (IsTrivialOnSplitCentre)
attribute [local instance] cuspLeviTensorRationalGroup cuspLeviTensorContinuousGroup
  cuspLeviTensorSmoothGroup cuspLeviTensorStableGroup cuspLeviTensorFormsGroup
  cuspLeviTensorRealizationGroup blockCompactMeasurableSpace blockCompactBorelSpace
  blockCompactSecondCountable levelGroup levelMeasurable levelBorel

open AdelicBlockParabolic AdelicBlockScalarSections
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n b : ℕ}
    (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = n)
    (S : ∀ i, CuspidalOperatorRealization F (d i))
local notation "M" => FullLevi F (cuspidalDatumShape d hd)

/-- Every one-block restriction, with all other blocks arbitrary, satisfies
all compact tests for the corresponding cuspidal realization. -/
def HasBlockCoefficientTests (f : M → ℂ) : Prop :=
  ∀ (i : Fin b) (m : M), HasCoefficientTests (S i) (fun y => f (Function.update m i y))

/-- One test per block reproduces the slices uniformly in the complementary blocks. -/
def HasReproducingBlockAverages (f : M → ℂ) : Prop :=
  ∀ i : Fin b, ∃ (J : OpenSubgroup (FiniteAdelicGL F (d i + 1))) (_ : CompactSpace J)
    (w : C(standardInfiniteCompact F (d i + 1), ℂ)), w ∈ finiteWeights ∧
      ∀ m : M, levelCompactAverage J w (fun y => f (Function.update m i y)) =
        fun y => f (Function.update m i y)

variable {d hd S}

/-- Uniform reproduction upgrades the block tests to an algebraic tensor expansion. -/
theorem HasBlockCoefficientTests.mem_blockCoefficientSpan
    {f : M → ℂ} (H : HasBlockCoefficientTests d hd S f)
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hr : HasReproducingBlockAverages d hd f) :
    f ∈ blockCoefficientSpan F d hd S := by
  classical
  choose J hJ w hw hwm using hr
  let Q := fun i => projectedCoefficientSpan (J i) (S i) (w i)
  have : ∀ i, FiniteDimensional ℂ (Q i) := fun i =>
    finiteDimensional_projectedCoefficientSpan (J i) (S i) (hS i) (w i) (hw i)
  let e := fun i => (LinearMap.id : (AdelicGL F (d i + 1) → ℂ) →ₗ[ℂ] (AdelicGL F (d i + 1) → ℂ))
  have hs : ∀ (i : Fin b) (m : M), ∃ v : Q i, e i v.val = fun y => f (Function.update m i y) := by
    intro i m
    exact ⟨⟨_, H i m (J i) (w i) (hw i)⟩, hwm i m⟩
  obtain ⟨t, ht⟩ := exists_tensor_of_finiteDimensional_slices e (fun _ => Function.injective_id) Q f hs
  rw [← ht]
  clear ht
  change functionTensorEvaluation e (PiTensorProduct.map (fun i => (Q i).subtype) t) ∈ _
  rw [functionTensorEvaluation_map]
  induction t using PiTensorProduct.induction_on with
  | add t u ht hu => rw [map_add]; exact Submodule.add_mem _ ht hu
  | smul_tprod c v =>
    rw [map_smul]
    refine Submodule.smul_mem _ c (Submodule.subset_span ?_)
    have hv : ∀ i, (v i).val ∈ LinearMap.range ((S i).realization.coefficientEvaluation F) :=
      fun i => projectedCoefficientSpan_le (J i) (S i) (hS i) (w i) (hw i) (v i).property
    choose a ha using hv
    refine ⟨a, funext fun m => ?_⟩
    rw [functionTensorEvaluation_tprod]
    exact Finset.prod_congr rfl fun i _ => congrFun (ha i) (m i)

end Langlands.Global.GeneralLinearResidual
