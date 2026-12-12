import Langlands.BaseChange.Unitary.SimilitudeLeviProductCoefficientValuation
import Langlands.BaseChange.Unitary.SimilitudeEtaleCycle
import Langlands.BaseChange.CyclicAlgebraBaseChange

/-! # Cyclic coefficient coordinates for the leading blocks of a standard Levi

When the base coefficient algebra is a field, evaluation identifies it with
its unique component. Over this component the upper coefficient product is
the scalar extension of the cyclic multiplier algebra, with the cyclic action
on the multiplier tensor factor. -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (E : UnramifiedSimilitudeDatum F n)

local instance : Algebra F E.base.M := E.base.scalar.toAlgebra

local instance (i : E.base.unitary.W) : Algebra F (E.base.unitary.B i) :=
  ((Pi.evalRingHom _ i).comp E.base.scalar).toAlgebra

variable (hE : IsField E.base.M) (i : E.base.unitary.W)

local notation "K" => E.base.unitary.B i

private def coefficientFieldAlgEquiv : E.base.M ≃ₐ[F] K where
  __ := E.coefficientFieldEquiv hE i
  commutes' _ := rfl

private abbrev upperCoefficientAlgebra (w : E.upper.unitary.W) :
    Algebra K (E.upper.unitary.B w) :=
  ((Pi.evalRingHom _ w).comp
    (E.coefficientExtend.comp (E.coefficientFieldEquiv hE i).symm.toRingHom)).toAlgebra

private def coefficientTensorEquiv :
    letI := E.upperCoefficientAlgebra hE i
    (K ⊗[F] E.extension.L) ≃ₐ[K] E.upper.M := by
  letI := E.upperCoefficientAlgebra hE i
  let e := (Algebra.TensorProduct.comm F K E.extension.L).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : E.extension.L ≃ₐ[F] E.extension.L)
      (E.coefficientFieldAlgEquiv hE i).symm)
  refine { e.toRingEquiv.trans E.tensorCoordinates with commutes' := fun x => ?_ }
  change E.tensorCoordinates (1 ⊗ₜ[F] (E.coefficientFieldEquiv hE i).symm x) =
    E.coefficientExtend ((E.coefficientFieldEquiv hE i).symm x)
  rw [E.tensorCoordinates_tmul, map_one, one_mul]

private theorem coefficientTensorEquiv_tmul (x : K) (s : E.extension.L) :
    letI := E.upperCoefficientAlgebra hE i
    E.coefficientTensorEquiv hE i (x ⊗ₜ[F] s) =
      E.upper.scalar s * E.coefficientExtend ((E.coefficientFieldEquiv hE i).symm x) := by
  change E.tensorCoordinates (s ⊗ₜ[F] (E.coefficientFieldEquiv hE i).symm x) = _
  exact E.tensorCoordinates_tmul _ _

private theorem finite_upperCoefficient :
    letI := E.upperCoefficientAlgebra hE i
    Module.Finite K E.upper.M := by
  let := E.upperCoefficientAlgebra hE i
  let : Module.Finite F E.extension.L := E.cyclic.1
  let : Module.Finite K (K ⊗[F] E.extension.L) :=
    Module.Finite.of_basis (Algebra.TensorProduct.basis K (Module.finBasis F E.extension.L))
  exact Module.Finite.of_surjective (E.coefficientTensorEquiv hE i).toLinearMap
    (E.coefficientTensorEquiv hE i).surjective

/-- The extended coefficient algebra as unramified étale coordinates over the
unique base coefficient field. -/
def coefficientCoordinates : UnramifiedEtaleCoordinates K := by
  letI := E.upperCoefficientAlgebra hE i
  letI : Module.Finite K E.upper.M := E.finite_upperCoefficient hE i
  refine {
    I := E.upper.unitary.W
    B := E.upper.unitary.B
    algebra := E.upperCoefficientAlgebra hE i
    localData := E.upper.unitary.localData
    nonempty := ?_
    finiteOver := ?_
    unramified := ?_ }
  · by_contra h
    obtain ⟨j⟩ := E.extension.nonempty
    have hh : E.upper.scalar 0 = E.upper.scalar 1 := funext fun w => (h ⟨w⟩).elim
    exact (zero_ne_one : (0 : E.extension.B j) ≠ 1)
      (congrFun (E.upper.scalar_closedEmbedding.injective hh) j)
  · intro w
    exact Module.Finite.of_surjective (Pi.evalAlgHom K E.upper.unitary.B w).toLinearMap
      (Function.surjective_eval w)
  · intro w x
    let y := (E.coefficientFieldEquiv hE i).symm x
    change (E.upper.unitary.localData w).discreteValuation (E.coefficientExtend y w) =
      (E.base.unitary.localData i).discreteValuation x
    obtain ⟨j, _, hall⟩ := E.base.exists_fixedIndex_of_isField hE
    rw [E.coefficientExtend_apply, E.discreteValuation_componentExtend_of_isField hE,
      (hall (E.componentSource w)).trans (hall i).symm]
    exact congrArg (E.base.unitary.localData i).discreteValuation
      ((E.coefficientFieldEquiv hE i).apply_symm_apply x)

@[simp] theorem algebraMap_coefficientCoordinates (x : K) :
    algebraMap K (E.coefficientCoordinates hE i).L x =
      E.coefficientExtend ((E.coefficientFieldEquiv hE i).symm x) := rfl

/-- On the extended coefficient algebra the given cyclic generator fixes the
base coefficient field. -/
def coefficientGenerator : (E.coefficientCoordinates hE i).L ≃ₐ[K]
    (E.coefficientCoordinates hE i).L where
  __ := E.coefficientAction
  commutes' x := E.coefficientAction_extend ((E.coefficientFieldEquiv hE i).symm x)

@[simp] theorem coefficientGenerator_apply (x : (E.coefficientCoordinates hE i).L) :
    E.coefficientGenerator hE i x = E.coefficientAction x := rfl

theorem coefficientGenerator_cyclic :
    IsCyclicAlgebra (E.coefficientGenerator hE i) E.degree := by
  let := E.upperCoefficientAlgebra hE i
  let ρ := E.coefficientTensorEquiv hE i
  have hσ := cyclicAlgebraBaseChange F E.extension.L K E.generator E.degree E.cyclic
  have hconj : ρ.autCongr (tensorFactorAut K E.generator) = E.coefficientGenerator hE i := by
    apply AlgEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := ρ.surjective z
    simp only [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    change ρ (tensorFactorAut K E.generator x) = E.coefficientAction (ρ x)
    refine TensorProduct.inductionOn x ?_ ?_
    · intro x s
      rw [tensorFactorAut_tmul, show ρ (x ⊗ₜ[F] E.generator s) = _ from
        E.coefficientTensorEquiv_tmul hE i x (E.generator s),
        show ρ (x ⊗ₜ[F] s) = _ from E.coefficientTensorEquiv_tmul hE i x s,
        map_mul, E.coefficientAction_scalar, E.coefficientAction_extend]
    · intro x y hx hy
      simp only [map_add, hx, hy]
  refine ⟨E.finite_upperCoefficient hE i, ρ.toLinearEquiv.finrank_eq.symm.trans hσ.2.1,
    inferInstance, ?_, ?_⟩
  · exact (congrArg orderOf hconj.symm).trans
      ((orderOf_injective ρ.autCongr.toMonoidHom ρ.autCongr.injective
        (tensorFactorAut K E.generator)).trans hσ.2.2.2.1)
  · intro x hx
    obtain ⟨y, rfl⟩ := (E.coefficientAction_fixed x).mp hx
    refine ⟨E.coefficientFieldEquiv hE i y, ?_⟩
    rw [E.algebraMap_coefficientCoordinates, RingEquiv.symm_apply_apply]

/-- The cycle of coefficient fields used for transfer on each leading linear block. -/
def coefficientCycle : (E.coefficientCoordinates hE i).Cycle (E.coefficientGenerator hE i)
    E.degree :=
  (E.coefficientCoordinates hE i).cycle (E.coefficientGenerator_cyclic hE i)

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
