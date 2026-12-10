import Langlands.BaseChange.Unitary.SimilitudeSplitLevel
import Langlands.Galois.Local.AbsoluteDefinitions
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The topology and integer ring of the unramified coefficient algebra -/

noncomputable section

set_option autoImplicit false

open Filter Set Topology

namespace Langlands.BaseChange.Unitary

namespace UnramifiedEtaleCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedEtaleCoordinates F)

/-- The algebra map into a component field is continuous for the supplied topologies. -/
theorem continuous_componentAlgebraMap (i : E.I) : Continuous (algebraMap F (E.B i)) := by
  refine continuous_of_continuousAt_zero (algebraMap F (E.B i)).toAddMonoidHom ?_
  change Tendsto (algebraMap F (E.B i)) (𝓝 0) (𝓝 (algebraMap F (E.B i) 0))
  rw [map_zero, (IsValuativeTopology.hasBasis_nhds_zero' F).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds_zero' (E.B i))]
  let eF := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  let eL := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (E.B i)
  intro r hr
  refine ⟨eF.symm (eL r), by simpa using hr, ?_⟩
  intro x hx
  change ValuativeRel.valuation F x < eF.symm (eL r) at hx
  change ValuativeRel.valuation (E.B i) (algebraMap F (E.B i) x) < r
  apply eL.strictMono.lt_iff_lt.mp
  change (E.localData i).discreteValuation (algebraMap F (E.B i) x) < eL r
  rw [E.unramified]
  change eF (ValuativeRel.valuation F x) < eL r
  simpa only [eF.apply_symm_apply] using eF.strictMono hx

/-- The product topology on the coefficient algebra is the finite-dimensional module topology. -/
theorem isModuleTopology : IsModuleTopology F E.L := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let (i : E.I) : ContinuousSMul F (E.B i) := by
    constructor
    simp only [Algebra.smul_def]
    exact ((E.continuous_componentAlgebraMap i).comp continuous_fst).mul continuous_snd
  let (i : E.I) : T2Space (E.B i) := (E.localData i).fieldT2
  let (i : E.I) : IsModuleTopology F (E.B i) := isModuleTopologyOfFiniteDimensional
  exact inferInstanceAs (IsModuleTopology F (∀ i, E.B i))

/-- Every automorphism of the coefficient algebra over the base field is continuous. -/
theorem continuous_algEquiv (σ : E.L ≃ₐ[F] E.L) : Continuous σ := by
  let := E.isModuleTopology
  exact IsModuleTopology.continuous_of_linearMap σ.toLinearEquiv.toLinearMap

/-- An algebra automorphism viewed as a homeomorphism of the coefficient algebra. -/
def algEquivHomeomorph (σ : E.L ≃ₐ[F] E.L) : E.L ≃ₜ E.L where
  toEquiv := σ.toEquiv
  continuous_toFun := E.continuous_algEquiv σ
  continuous_invFun := E.continuous_algEquiv σ.symm

private theorem mem_integers_iff_discreteValuation_le_one {K : Type*} [Field K]
    (T : LocalFieldData K) (x : K) : x ∈ T.Integers ↔ T.discreteValuation x ≤ 1 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  change ValuativeRel.valuation K x ≤ 1 ↔ e (ValuativeRel.valuation K x) ≤ 1
  rw [← map_one e]
  exact e.strictMono.le_iff_le.symm

/-- Integrality of a scalar is equivalent to integrality of its image in the upper algebra. -/
theorem algebraMap_mem_integralCoefficients_iff (x : F) :
    algebraMap F E.L x ∈ E.integralCoefficients ↔ x ∈ (LocalFieldData.ofInstances F).Integers := by
  change (∀ i, algebraMap F (E.B i) x ∈ (E.localData i).Integers) ↔ _
  simp only [mem_integers_iff_discreteValuation_le_one, E.unramified]
  exact ⟨fun h => h (Classical.choice inferInstance), fun h _ => h⟩

/-- An automorphism over the base field preserves and reflects integrality in the coefficient
algebra. -/
theorem algEquiv_mem_integralCoefficients_iff (σ : E.L ≃ₐ[F] E.L) (x : E.L) :
    σ x ∈ E.integralCoefficients ↔ x ∈ E.integralCoefficients := by
  simp only [← E.hasCompactPowers_iff]
  constructor
  · intro hx
    have h := hx.map σ.symm.toMonoidHom (E.continuous_algEquiv σ.symm)
    change HasCompactPowers (σ.symm (σ x)) at h
    simpa only [AlgEquiv.symm_apply_apply] using h
  · intro hx
    exact hx.map σ.toMonoidHom (E.continuous_algEquiv σ)

end UnramifiedEtaleCoordinates

end Langlands.BaseChange.Unitary
