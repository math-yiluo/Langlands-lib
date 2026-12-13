import Langlands.Covering.KazhdanPatterson.KPTorusFunctionalCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Bounding a transpose on torus evaluations by a common operator -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction
attribute [-instance] NormalizedTwoCocycle.Extension.instTopologicalSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "T̃" => leviPreimage (singletons (r + 1)) σ

set_option maxHeartbeats 900000 in
/-- If each row of a map on dual inducing spaces factors through the same endomorphism,
its rank is bounded by the rank of that endomorphism. -/
theorem finrank_range_le_of_torusEvaluation_factor (hn : (n : F) ≠ 0)
    (P Q : KPPrincipalSeriesCharacter σ D ε) :
    letI := D.topology
    ∀ (T : Module.Dual ℂ Q.torusRepresentation.obj.obj →ₗ[ℂ]
        Module.Dual ℂ P.torusRepresentation.obj.obj)
      (M : Module.End ℂ P.torusRepresentation.obj.obj),
      (∀ b : T̃, ∃ ℓ : Module.Dual ℂ P.torusRepresentation.obj.obj,
        ∀ v, T (Q.torusEvaluation b) v = ℓ (M v)) →
      Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (LinearMap.range M) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro T M h
  have : FiniteDimensional ℂ P.torusRepresentation.obj.obj := P.finiteDimensional_torusRepresentation hn
  have : Q.subgroup.FiniteIndex := Q.subgroup_finiteIndex hn
  let : Fintype (T̃ ⧸ Q.subgroup) := Subgroup.fintypeQuotientOfFiniteIndex
  rw [← LinearMap.finrank_range_dualMap_eq_finrank_range M]
  apply Submodule.finrank_mono
  rintro _ ⟨m, rfl⟩
  rw [Q.eq_sum_torusEvaluationDual hn m, map_sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [map_smul]
  obtain ⟨ℓ, hℓ⟩ := h q.out
  exact Submodule.smul_mem _ _ ⟨ℓ, LinearMap.ext fun v => (hℓ v).symm⟩

end Langlands.KazhdanPatterson
