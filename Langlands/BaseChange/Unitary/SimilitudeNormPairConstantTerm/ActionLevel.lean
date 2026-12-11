import Langlands.BaseChange.Unitary.SimilitudeEtaleTopology

/-! # The cyclic action preserves the hyperspecial subgroup

The extended coefficient algebra of an unramified similitude datum is a finite-dimensional
algebra over the base field, through the scalars of the unramified algebra. Its product
topology is the finite-dimensional module topology, so the generator of the cyclic action,
which is linear over the base field, is continuous. A continuous ring endomorphism preserves
elements whose powers lie in a compact set, and in the product of local fields these are
the elements with integral components. Hence the cyclic action on matrices preserves the
integral matrices, and the cyclic action on the upper similitude group preserves its
hyperspecial subgroup. -/

noncomputable section

set_option autoImplicit false

open Filter Set Topology
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

namespace UnramifiedSimilitudeDatum

universe u v z w a b r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-- The base field maps to the extended coefficients through the unramified algebra. -/
abbrev upperScalarHom : F →+* D.upper.M := D.upper.scalar.comp (algebraMap F D.extension.L)

theorem continuous_upperScalarHom : Continuous D.upperScalarHom :=
  D.upper.scalar_closedEmbedding.continuous.comp
    (continuous_pi fun i => D.extension.continuous_componentAlgebraMap i)

/-- A component field of the extended coefficients as an algebra over the base field. -/
abbrev componentAlgebra (k : D.upper.unitary.W) : Algebra F (D.upper.unitary.B k) :=
  ((Pi.evalRingHom D.upper.unitary.B k).comp D.upperScalarHom).toAlgebra

section ComponentAlgebra

attribute [local instance] componentAlgebra

theorem algebraMap_upper (c : F) :
    algebraMap F D.upper.M c = D.upper.scalar (algebraMap F D.extension.L c) :=
  rfl

/-- The extended coefficient algebra is finite-dimensional over the base field. -/
theorem finite_upper : Module.Finite F D.upper.M := by
  let : Algebra F D.base.M := D.base.scalar.toAlgebra
  have : Module.Finite F D.base.M :=
    Module.finite_of_finrank_pos (by rw [D.quadratic]; norm_num)
  let e : (D.extension.L ⊗[F] D.base.M) →ₗ[F] D.upper.M :=
    { toFun := D.tensorCoordinates
      map_add' := map_add _
      map_smul' := fun c t => by
        have hs : c • t = algebraMap F (D.extension.L ⊗[F] D.base.M) c * t :=
          Algebra.smul_def c t
        rw [RingHom.id_apply, hs, map_mul, Algebra.smul_def]
        congr 1
        rw [Algebra.TensorProduct.algebraMap_apply, D.tensorCoordinates_tmul, map_one, mul_one]
        rfl }
  exact Module.Finite.of_surjective e D.tensorCoordinates.surjective

theorem finite_component (k : D.upper.unitary.W) :
    Module.Finite F (D.upper.unitary.B k) := by
  have := D.finite_upper
  exact Module.Finite.of_surjective (LinearMap.proj k : D.upper.M →ₗ[F] _)
    (Function.surjective_eval k)

theorem continuousSMul_component (k : D.upper.unitary.W) :
    ContinuousSMul F (D.upper.unitary.B k) := by
  constructor
  simp only [Algebra.smul_def]
  exact (((continuous_apply k).comp D.continuous_upperScalarHom).comp continuous_fst).mul
    continuous_snd

/-- The product topology on the extended coefficients is the module topology over the base
field. -/
theorem isModuleTopology_upper : IsModuleTopology F D.upper.M := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let (k : D.upper.unitary.W) : ContinuousSMul F (D.upper.unitary.B k) :=
    D.continuousSMul_component k
  let (k : D.upper.unitary.W) : T2Space (D.upper.unitary.B k) :=
    (D.upper.unitary.localData k).fieldT2
  let (k : D.upper.unitary.W) : FiniteDimensional F (D.upper.unitary.B k) :=
    D.finite_component k
  let (k : D.upper.unitary.W) : IsModuleTopology F (D.upper.unitary.B k) :=
    isModuleTopologyOfFiniteDimensional
  exact inferInstanceAs (IsModuleTopology F (∀ k, D.upper.unitary.B k))

/-- The generator of the cyclic action on the extended coefficients, as a linear map over the
base field. -/
def coefficientActionLinear : D.upper.M →ₗ[F] D.upper.M where
  toFun := D.coefficientAction
  map_add' := map_add _
  map_smul' c m := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, D.algebraMap_upper,
      D.coefficientAction_scalar, AlgEquiv.commutes]

end ComponentAlgebra

/-- The generator of the cyclic action on the extended coefficients is continuous. -/
theorem continuous_coefficientAction : Continuous D.coefficientAction := by
  let (k : D.upper.unitary.W) : Algebra F (D.upper.unitary.B k) := D.componentAlgebra k
  have := D.isModuleTopology_upper
  exact IsModuleTopology.continuous_of_linearMap D.coefficientActionLinear

/-- The generator of the cyclic action preserves extended coefficients with integral
components. -/
theorem coefficientAction_mem_integers (m : D.upper.M)
    (hm : ∀ k, m k ∈ (D.upper.unitary.localData k).Integers) (k : D.upper.unitary.W) :
    D.coefficientAction m k ∈ (D.upper.unitary.localData k).Integers := by
  have h : HasCompactPowers m := (HasCompactPowers.pi_iff m).2 fun k =>
    (HasCompactPowers.iff_mem_integers _ _).2 (hm k)
  have h' := h.map D.coefficientAction.toMonoidHom D.continuous_coefficientAction
  exact (HasCompactPowers.iff_mem_integers _ _).1 ((HasCompactPowers.pi_iff _).1 h' k)

/-- The cyclic action on ambient matrix units preserves integral matrices. -/
theorem ambientAction_mem_order (x : D.upper.H) (hx : x.val ∈ D.upper.unitary.order) :
    (D.ambientAction x).val ∈ D.upper.unitary.order := by
  intro k i j
  have h := D.ambientAction_pow_apply 1 x k i j
  rw [pow_one, pow_one] at h
  rw [h]
  exact D.coefficientAction_mem_integers _ (fun k' => hx k' i j) k

/-- The cyclic action on the upper similitude group preserves its hyperspecial subgroup. -/
theorem action_mem_K [NeZero n] (g : D.upper.G) (hg : g ∈ D.upper.K.subgroup) :
    D.action g ∈ D.upper.K.subgroup := by
  have hg' : (D.upper.matrixUnit g).val ∈ D.upper.unitary.order ∧
      (D.upper.matrixUnit g)⁻¹.val ∈ D.upper.unitary.order := hg
  change (D.upper.matrixUnit (D.action g)).val ∈ D.upper.unitary.order ∧
      (D.upper.matrixUnit (D.action g))⁻¹.val ∈ D.upper.unitary.order
  rw [D.action_matrixUnit, ← map_inv]
  exact ⟨D.ambientAction_mem_order _ hg'.1, D.ambientAction_mem_order _ hg'.2⟩

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
