import Langlands.Algebra.BrauerSemilinear
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ActionLevel
import Langlands.BaseChange.Unitary.SimilitudeRealizedBaseComparison

/-! # Scalar and coefficient comparison at the upper place -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Langlands.Shimura Langlands.Shimura.FiniteUnitary Langlands.Global NumberField
open _root_.Algebra
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

variable {F k M L B : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

local notation "K₀" => FiniteCompletion k D.v₀
local notation "Z₀" => LocalCenter k M D.v₀
local notation "T₀" => (K₀ ⊗[k] L)
local notation "Z₁" => (T₀ ⊗[K₀] Z₀)
local notation "c₀" => localConjugation k M D.v₀

local instance : Algebra F E.base.M := E.base.scalar.toAlgebra
local instance : Algebra F E.upper.M := E.upperScalarHom.toAlgebra
local instance upperScalarTopology : TopologicalSpace T₀ := moduleTopology K₀ T₀
local instance upperCoefficientTopology : TopologicalSpace Z₁ := moduleTopology K₀ Z₁

/-- The generator on the completed scalar algebra at the prescribed place. -/
def realizedUpperScalarAction : T₀ ≃ₐ[K₀] T₀ :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : K₀ ≃ₐ[K₀] K₀) D.generator

/-- The realized upper coefficients have the generator acting on the scalar factor. -/
def realizedUpperCoefficientAction : Z₁ ≃ₐ[K₀] Z₁ :=
  Algebra.TensorProduct.congr (realizedUpperScalarAction D) (AlgEquiv.refl : Z₀ ≃ₐ[K₀] Z₀)

/-- The coefficient isomorphism induced by the two semilinear factors. -/
def realizedUpperCoefficient (α : F ≃+* K₀) (β : E.base.M ≃+* Z₀) (e : E.extension.L ≃+* T₀)
    (hβ : ∀ x : F, β (E.base.scalar x) = algebraMap K₀ Z₀ (α x))
    (he : ∀ x : F, e (algebraMap F E.extension.L x) = algebraMap K₀ T₀ (α x)) :
    E.upper.M ≃+* Z₁ :=
  let b : (E.extension.L ⊗[F] E.base.M) ≃+* Z₁ :=
    Langlands.Brauer.tensorSemilinearEquiv (K := F) (L := K₀) α e β he hβ
  E.tensorCoordinates.symm.trans b

variable (α : F ≃+* FiniteCompletion k D.v₀)
  (β : E.base.M ≃+* LocalCenter k M D.v₀)
  (e : E.extension.L ≃+* (FiniteCompletion k D.v₀ ⊗[k] L))
  (hβ : ∀ x : F, β (E.base.scalar x) =
    algebraMap (FiniteCompletion k D.v₀) (LocalCenter k M D.v₀) (α x))
  (he : ∀ x : F, e (algebraMap F E.extension.L x) =
    algebraMap (FiniteCompletion k D.v₀) (FiniteCompletion k D.v₀ ⊗[k] L) (α x))

@[simp] theorem realizedUpperCoefficient_mul (s : E.extension.L) (m : E.base.M) :
    realizedUpperCoefficient D E α β e hβ he (E.upper.scalar s * E.coefficientExtend m) =
      ((e s : T₀) ⊗ₜ[K₀] (β m : Z₀) : Z₁) := by
  rw [← E.tensorCoordinates_tmul, realizedUpperCoefficient, RingEquiv.trans_apply,
    RingEquiv.symm_apply_apply, Langlands.Brauer.tensorSemilinearEquiv_tmul]

@[simp] theorem realizedUpperCoefficient_scalar (s : E.extension.L) :
    realizedUpperCoefficient D E α β e hβ he (E.upper.scalar s) =
      algebraMap T₀ Z₁ (e s) := by
  change _ = (e s : T₀) ⊗ₜ[K₀] (1 : Z₀)
  simpa only [map_one, mul_one] using
    realizedUpperCoefficient_mul D E α β e hβ he s 1

@[simp] theorem realizedUpperCoefficient_extend (m : E.base.M) :
    realizedUpperCoefficient D E α β e hβ he (E.coefficientExtend m) =
      ((1 : T₀) ⊗ₜ[K₀] (β m : Z₀) : Z₁) := by
  simpa only [map_one, one_mul] using realizedUpperCoefficient_mul D E α β e hβ he 1 m

/-- The completed coefficient isomorphism intertwines the adjoint coefficient involutions. -/
theorem realizedUpperCoefficient_conj (hconj : ∀ m : E.base.M, β (E.base.unitary.coefficientConjugation m) =
    c₀ (β m)) (x : E.upper.M) :
    realizedUpperCoefficient D E α β e hβ he (E.upper.unitary.coefficientConjugation x) =
      (c₀).baseChange T₀ (realizedUpperCoefficient D E α β e hβ he x) := by
  obtain ⟨y, rfl⟩ := E.tensorCoordinates.surjective x
  induction y using TensorProduct.inductionOn with
  | tmul s m =>
    have hfix : E.upper.unitary.coefficientConjugation (E.upper.scalar s) = E.upper.scalar s :=
      (E.upper.fixedCoefficients _).mpr ⟨s, rfl⟩
    rw [E.tensorCoordinates_tmul, map_mul, hfix, ← E.coefficientExtend_conj,
      realizedUpperCoefficient_mul, realizedUpperCoefficient_mul,
      AlgebraInvolution.baseChange_tmul, hconj]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The completed coefficient isomorphism intertwines the prescribed generator actions. -/
theorem realizedUpperCoefficient_action (hact : ∀ s : E.extension.L, e (E.generator s) =
    realizedUpperScalarAction D (e s)) (x : E.upper.M) :
    realizedUpperCoefficient D E α β e hβ he (E.coefficientAction x) =
      realizedUpperCoefficientAction D (realizedUpperCoefficient D E α β e hβ he x) := by
  obtain ⟨y, rfl⟩ := E.tensorCoordinates.surjective x
  induction y using TensorProduct.inductionOn with
  | tmul s m =>
    rw [E.tensorCoordinates_tmul, map_mul, E.coefficientAction_scalar,
      E.coefficientAction_extend, realizedUpperCoefficient_mul, realizedUpperCoefficient_mul, hact]
    rfl
  | add y z hy hz => simp only [map_add, hy, hz]

include he in
/-- The scalar isomorphism of the realization respects the finite-dimensional topologies. -/
theorem realizedUpperScalar_continuous (hα : Continuous α) (hα' : Continuous α.symm) :
    Continuous e ∧ Continuous e.symm := by
  let : IsModuleTopology F E.extension.L := E.extension.isModuleTopology
  refine ⟨continuous_ringEquiv_of_moduleTopology α e hα he,
    continuous_ringEquiv_of_moduleTopology α.symm e.symm hα' ?_⟩
  intro t
  apply e.injective
  rw [e.apply_symm_apply, he, α.apply_symm_apply]

/-- The scalar-extended coefficient isomorphism respects the product and module topologies. -/
theorem realizedUpperCoefficient_continuous (hα : Continuous α) (hα' : Continuous α.symm) :
    Continuous (realizedUpperCoefficient D E α β e hβ he) ∧
      Continuous (realizedUpperCoefficient D E α β e hβ he).symm := by
  let : IsModuleTopology F E.upper.M :=
    E.upper.coefficient_isModuleTopology E.upperScalarHom E.continuous_upperScalarHom E.finite_upper
  let b := realizedUpperCoefficient D E α β e hβ he
  have hb (x : F) : b (algebraMap F E.upper.M x) = algebraMap K₀ Z₁ (α x) := by
    change b (E.upper.scalar (algebraMap F E.extension.L x)) = _
    rw [realizedUpperCoefficient_scalar, he, IsScalarTower.algebraMap_apply K₀ T₀ Z₁]
  refine ⟨continuous_ringEquiv_of_moduleTopology α b hα hb,
    continuous_ringEquiv_of_moduleTopology α.symm b.symm hα' ?_⟩
  intro t
  apply b.injective
  rw [b.apply_symm_apply, hb, α.apply_symm_apply]

end Langlands.BaseChange.Unitary
