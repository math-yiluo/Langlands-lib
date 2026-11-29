import Langlands.Algebra.BaseChangeEigenvectors
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Free

/-! # Centralizers and centers under extension of the scalar field -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Algebra.TensorProduct
open scoped TensorProduct

universe u v w

variable {F : Type u} [Field F] (E : Type w) [Field E] [Algebra F E]
  {A : Type v} [Ring A] [Algebra F A]

/-- The scalar-extended commutator map is the commutator of the included element. -/
theorem adjointEndomorphism_baseChange (x : A) :
    adjointEndomorphism E ((1 : E) ⊗ₜ[F] x) = (adjointEndomorphism F x).baseChange E := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro e y
  simp only [adjointEndomorphism_apply, tmul_mul_tmul, one_mul, mul_one,
    LinearMap.baseChange_tmul, TensorProduct.tmul_sub]

/-- The centralizer of a single element is the kernel of its commutator map. -/
theorem centralizer_singleton_toSubmodule_eq_ker (x : A) :
    (Subalgebra.centralizer F ({x} : Set A)).toSubmodule = (adjointEndomorphism F x).ker := by
  ext y
  rw [LinearMap.mem_ker, adjointEndomorphism_apply, sub_eq_zero]
  exact IdempotentCentralizer.mem_centralizer_singleton_iff F

private theorem ker_pi_adjoint_eq_center {ι : Type*} (b : Module.Basis ι F A) :
    (LinearMap.pi (fun i => adjointEndomorphism F (b i))).ker =
      (Subalgebra.center F A).toSubmodule := by
  ext z
  rw [LinearMap.mem_ker]
  change (fun i => adjointEndomorphism F (b i) z) = 0 ↔ z ∈ Subalgebra.center F A
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro hz y
    have h : adjointEndomorphism F z = 0 := by
      apply b.ext
      intro i
      have hi : adjointEndomorphism F (b i) z = 0 := congrFun hz i
      simp only [adjointEndomorphism_apply, sub_eq_zero] at hi
      rw [adjointEndomorphism_apply, LinearMap.zero_apply, hi, sub_self]
    have hzy : z * y - y * z = 0 := LinearMap.congr_fun h y
    exact (sub_eq_zero.mp hzy).symm
  · intro hz
    funext i
    exact sub_eq_zero.mpr (hz (b i))

/-- Scalar extension of the center as a subspace gives the center of the
scalar-extended algebra. -/
theorem center_toSubmodule_baseChange [FiniteDimensional F A] :
    (Subalgebra.center F A).toSubmodule.baseChange E =
      (Subalgebra.center E (E ⊗[F] A)).toSubmodule := by
  classical
  let ι := Fin (Module.finrank F A)
  let b : Module.Basis ι F A := Module.finBasis F A
  let L : A →ₗ[F] (ι → A) := LinearMap.pi fun i => adjointEndomorphism F (b i)
  let bE : Module.Basis ι E (E ⊗[F] A) := basis (R := F) E b
  let LE : (E ⊗[F] A) →ₗ[E] (ι → E ⊗[F] A) :=
    LinearMap.pi fun i => adjointEndomorphism E (bE i)
  let e := TensorProduct.piRight F E E (fun _ : ι => A)
  have hL : e.toLinearMap.comp (L.baseChange E) = LE := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c z
    funext i
    change (e (L.baseChange E (c ⊗ₜ[F] z))) i = adjointEndomorphism E (bE i) (c ⊗ₜ[F] z)
    rw [show bE i = (1 : E) ⊗ₜ[F] b i from basis_apply (A := E) b i,
      adjointEndomorphism_baseChange]
    simp only [e, LinearMap.baseChange_tmul, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul, L, LinearMap.pi_apply]
  have hker : (L.baseChange E).ker = LE.ker := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hL, LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · intro hz
      rw [hz, map_zero]
    · intro hz
      exact e.injective (hz.trans e.map_zero.symm)
  rw [← ker_pi_adjoint_eq_center b, ← ker_pi_adjoint_eq_center bE]
  change L.ker.baseChange E = LE.ker
  rw [← hker]
  exact (Langlands.Algebra.BaseChangeEigenvectors.ker_baseChange L).symm

/-- The centralizer subspace and the commutator image commute with extension
of the scalar field. -/
def CentralizerScalarExtensionStatement : Prop :=
  ∀ (F : Type u) [Field F] (E : Type w) [Field E] [Algebra F E]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A],
    (Subalgebra.center F A).toSubmodule.baseChange E =
      (Subalgebra.center E (E ⊗[F] A)).toSubmodule ∧
    ∀ x : A,
      let xE := (1 : E) ⊗ₜ[F] x
      (Subalgebra.centralizer F ({x} : Set A)).toSubmodule.baseChange E =
        (Subalgebra.centralizer E ({xE} : Set (E ⊗[F] A))).toSubmodule ∧
      (adjointEndomorphism F x).range.baseChange E = (adjointEndomorphism E xE).range

theorem centralizerScalarExtension : CentralizerScalarExtensionStatement.{u, v, w} := by
  intro F _ E _ _ A _ _ _
  refine ⟨center_toSubmodule_baseChange E, fun x => ?_⟩
  dsimp only
  rw [centralizer_singleton_toSubmodule_eq_ker, centralizer_singleton_toSubmodule_eq_ker,
    adjointEndomorphism_baseChange]
  exact ⟨(Langlands.Algebra.BaseChangeEigenvectors.ker_baseChange (adjointEndomorphism F x)).symm,
    (Langlands.Algebra.BaseChangeEigenvectors.range_baseChange_eq rfl).symm⟩

end Langlands.HarmonicAnalysis.UnitConjugation
