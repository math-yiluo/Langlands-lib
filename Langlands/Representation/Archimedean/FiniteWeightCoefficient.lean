import Langlands.Representation.CompactRepresentativeWeights
import Langlands.Representation.Archimedean.AdmissibleTensorCovariants

/-! # Realizing finite translation weights as continuous coefficients -/

open Langlands.CompactRepresentativeWeights Langlands.FiniteVectors
open scoped Topology

set_option autoImplicit false

namespace Langlands.Archimedean

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  (w : C(K, ℂ))

local notation "S" => orbitSubrepresentation leftRegular w
local notation "W" => orbitSpan leftRegular w

/-- Take the algebraic dual of the left-translation orbit span of a weight.
The dual action lets evaluation at the identity recover the weight without
inverting its argument. -/
noncomputable def finiteWeightDualAction : Representation ℂ K (Module.Dual ℂ W) :=
  (S).toRepresentation.dual

theorem exists_coefficient_finiteWeightDualAction :
    ∃ (x : Module.Dual ℂ W) (l : Module.Dual ℂ (Module.Dual ℂ W)),
      ∀ k, l (finiteWeightDualAction w k x) = w k := by
  let x : Module.Dual ℂ W := (ContinuousMap.evalCLM ℂ (1 : K)).toLinearMap.comp (W).subtype
  let v : W := ⟨w, self_mem_orbitSpan leftRegular w⟩
  refine ⟨x, Module.Dual.eval ℂ W v, fun k ↦ ?_⟩
  change w ((k⁻¹)⁻¹ * 1) = w k
  rw [inv_inv, mul_one]

variable [CompactSpace K]

theorem continuous_finiteWeightDualAction_coefficient (hw : w ∈ finiteWeights (K := K))
    (x : Module.Dual ℂ W) (l : Module.Dual ℂ (Module.Dual ℂ W)) :
    Continuous fun k ↦ l (finiteWeightDualAction w k x) := by
  let : FiniteDimensional ℂ (S).toSubmodule := (mem_finiteWeights w).mp hw
  refine continuous_dual_coefficients (S).toRepresentation ?_ x l
  intro v m
  have ho : Continuous fun k ↦ leftRegular k (v : C(K, ℂ)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : K × K ↦ (v : C(K, ℂ)) (p.1⁻¹ * p.2)
    exact v.val.continuous.comp (continuous_fst.inv.mul continuous_snd)
  have hv : Continuous fun k ↦ (S).toRepresentation k v :=
    Continuous.subtype_mk ho fun k ↦ (S).apply_mem_toSubmodule k v.property
  exact m.continuous_of_finiteDimensional.comp hv

end Langlands.Archimedean
