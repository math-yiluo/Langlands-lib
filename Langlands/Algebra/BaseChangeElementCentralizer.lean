import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer

/-! # Scalar extension of an element centralizer -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.CentralSimple

open TensorProduct.AlgebraTensorModule

variable {F : Type*} [CommRing F] {A : Type*} [Ring A] [Algebra F A]

private def centralizerCommutator (a : A) : A →ₗ[F] A :=
  LinearMap.mulLeft F a - LinearMap.mulRight F a

private theorem ker_centralizerCommutator (a : A) :
    LinearMap.ker (centralizerCommutator a) = (Subalgebra.centralizer F {a}).toSubmodule := by
  ext x
  simp only [LinearMap.mem_ker, centralizerCommutator, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, sub_eq_zero, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff,
    Set.mem_singleton_iff, forall_eq]

variable (R : Type*) [CommRing R] [Algebra F R] [Module.Flat F R]

/-- For a flat scalar extension, the commutator kernel becomes the extended centralizer. -/
def baseChangeElementCentralizer (a : A) :
    R ⊗[F] (Subalgebra.centralizer F {a}) ≃ₐ[R]
      Subalgebra.centralizer R {((1 : R) ⊗ₜ[F] a)} := by
  let S := Subalgebra.centralizer F {a}
  let aR : R ⊗[F] A := 1 ⊗ₜ[F] a
  let T := Subalgebra.centralizer R {aR}
  let j := Algebra.TensorProduct.map (AlgHom.id R R) S.val
  have hj : j.toLinearMap = lTensor R R S.val.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r z
    rfl
  have hcomm : lTensor R R (centralizerCommutator a) = centralizerCommutator aR := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r z
    simp only [aR, lTensor_tmul, centralizerCommutator, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, TensorProduct.tmul_sub]
  have hRange : j.toLinearMap.range = T.toSubmodule := by
    rw [hj, ← ker_centralizerCommutator, ← hcomm, Module.Flat.ker_lTensor_eq,
      ker_centralizerCommutator]
    rfl
  let f := j.codRestrict T fun z => by
    change j.toLinearMap z ∈ T.toSubmodule
    rw [← hRange]
    exact j.toLinearMap.mem_range_self z
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · have hjI : Function.Injective j := by
      change Function.Injective j.toLinearMap
      rw [hj]
      exact Module.Flat.lTensor_preserves_injective_linearMap S.val.toLinearMap Subtype.val_injective
    exact fun x y h => hjI (congrArg Subtype.val h)
  · intro z
    have hz : z.val ∈ j.toLinearMap.range := by
      rw [hRange]
      exact z.property
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, Subtype.ext hx⟩

@[simp]
theorem baseChangeElementCentralizer_val (a : A) (z : R ⊗[F] Subalgebra.centralizer F {a}) :
    (baseChangeElementCentralizer R a z).val =
      Algebra.TensorProduct.map (AlgHom.id R R) (Subalgebra.centralizer F {a}).val z := rfl

end Langlands.CentralSimple
