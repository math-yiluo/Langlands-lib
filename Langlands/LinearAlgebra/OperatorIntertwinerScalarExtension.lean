import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Scalar extension of intertwiners of families of operators -/

noncomputable section

open TensorProduct
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands

variable {k L I X Y : Type*} [Field k] [Field L] [Algebra k L]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- The subspace of linear maps intertwining each pair of operators indexed by `I`. -/
def operatorIntertwiners (A : I → Module.End k X) (B : I → Module.End k Y) :
    Submodule k (X →ₗ[k] Y) where
  carrier := {f | ∀ i x, f (A i x) = B i (f x)}
  zero_mem' := by simp
  add_mem' {f g} hf hg i x := by simp only [LinearMap.add_apply, map_add, hf i x, hg i x]
  smul_mem' a f hf i x := by simp only [LinearMap.smul_apply, map_smul, hf i x]

@[simp] theorem mem_operatorIntertwiners {A : I → Module.End k X} {B : I → Module.End k Y}
    {f : X →ₗ[k] Y} : f ∈ operatorIntertwiners A B ↔ ∀ i x, f (A i x) = B i (f x) := Iff.rfl

variable (L) (A : I → Module.End k X) (B : I → Module.End k Y)

/-- The scalar extension of an intertwiner still intertwines the extended operators. -/
def operatorIntertwinersBaseChangeMap :
    L ⊗[k] operatorIntertwiners A B →ₗ[L]
      operatorIntertwiners (fun i => (A i).baseChange L) (fun i => (B i).baseChange L) :=
  ((LinearMap.baseChangeHom k L X Y).comp (operatorIntertwiners A B).subtype).liftBaseChange L
    |>.codRestrict _ (by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a f =>
        apply Submodule.smul_mem
        intro i x
        change (f : X →ₗ[k] Y).baseChange L ((A i).baseChange L x) =
          (B i).baseChange L ((f : X →ₗ[k] Y).baseChange L x)
        induction x using TensorProduct.inductionOn with
        | tmul b x =>
          simp only [LinearMap.baseChange_tmul]
          rw [(mem_operatorIntertwiners.mp f.property) i x]
        | add x y hx hy => simp only [map_add, hx, hy]
      | add s t hs ht =>
        rw [map_add]
        exact Submodule.add_mem _ hs ht)

@[simp] theorem operatorIntertwinersBaseChangeMap_tmul (a : L) (f : operatorIntertwiners A B) :
    (operatorIntertwinersBaseChangeMap L A B (a ⊗ₜ[k] f) :
      L ⊗[k] X →ₗ[L] L ⊗[k] Y) = a • (f : X →ₗ[k] Y).baseChange L := rfl

variable {L} {J : Type*} [DecidableEq J]

private def tensorCoeff (b : Module.Basis J k L) (j : J)
    (Z : Type*) [AddCommGroup Z] [Module k Z] : L ⊗[k] Z →ₗ[k] Z :=
  (Finsupp.lapply j).comp (TensorProduct.equivFinsuppOfBasisLeft (N := Z) b).toLinearMap

@[simp] private theorem tensorCoeff_tmul (b : Module.Basis J k L) (j : J)
    {Z : Type*} [AddCommGroup Z] [Module k Z] (a : L) (z : Z) :
    tensorCoeff b j Z (a ⊗ₜ[k] z) = b.repr a j • z :=
  TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply _ _ _ _

private theorem tensor_eq_of_coeff_eq (b : Module.Basis J k L)
    {Z : Type*} [AddCommGroup Z] [Module k Z] {s t : L ⊗[k] Z}
    (h : ∀ j, tensorCoeff b j Z s = tensorCoeff b j Z t) : s = t :=
  (TensorProduct.equivFinsuppOfBasisLeft (N := Z) b).injective (Finsupp.ext h)

private theorem tensorCoeff_baseChange (b : Module.Basis J k L) (j : J)
    (f : X →ₗ[k] Y) (t : L ⊗[k] X) :
    tensorCoeff b j Y (f.baseChange L t) = f (tensorCoeff b j X t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x => simp
  | add s t hs ht => simp only [map_add, hs, ht]

variable (L)

private theorem tensorCoeff_operatorIntertwinersBaseChangeMap (b : Module.Basis J k L)
    (j : J) (t : L ⊗[k] operatorIntertwiners A B) (x : X) :
    tensorCoeff b j Y ((operatorIntertwinersBaseChangeMap L A B t :
      L ⊗[k] X →ₗ[L] L ⊗[k] Y) (1 ⊗ₜ[k] x)) =
      (tensorCoeff b j (operatorIntertwiners A B) t : X →ₗ[k] Y) x := by
  induction t using TensorProduct.inductionOn with
  | tmul a f =>
    simp only [operatorIntertwinersBaseChangeMap_tmul, LinearMap.smul_apply,
      LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul, mul_one, tensorCoeff_tmul,
      Submodule.coe_smul]
  | add s t hs ht =>
    simp only [map_add, Submodule.coe_add, LinearMap.add_apply, hs, ht]

private def coefficientIntertwiner (b : Module.Basis J k L) (j : J)
    (f : operatorIntertwiners (fun i => (A i).baseChange L) (fun i => (B i).baseChange L)) :
    operatorIntertwiners A B :=
  ⟨(tensorCoeff b j Y).comp ((f : L ⊗[k] X →ₗ[L] L ⊗[k] Y).restrictScalars k) |>.comp
      (TensorProduct.mk k L X 1), by
    intro i x
    change tensorCoeff b j Y (f.1 (1 ⊗ₜ[k] A i x)) = B i (tensorCoeff b j Y (f.1 (1 ⊗ₜ[k] x)))
    rw [← LinearMap.baseChange_tmul, mem_operatorIntertwiners.mp f.property,
      tensorCoeff_baseChange]⟩

private theorem operatorIntertwinersBaseChangeMap_injective :
    Function.Injective (operatorIntertwinersBaseChangeMap L A B) := by
  classical
  let b := Module.Free.chooseBasis k L
  intro s t h
  apply tensor_eq_of_coeff_eq b
  intro j
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [← tensorCoeff_operatorIntertwinersBaseChangeMap L A B b j s x,
    ← tensorCoeff_operatorIntertwinersBaseChangeMap L A B b j t x, h]

private theorem operatorIntertwinersBaseChangeMap_surjective [Module.Finite k X] :
    Function.Surjective (operatorIntertwinersBaseChangeMap L A B) := by
  classical
  intro f
  let b := Module.Free.chooseBasis k L
  let bx := Module.finBasis k X
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := Y) b
  let s := Finset.univ.biUnion fun i => (e (f.1 (1 ⊗ₜ[k] bx i))).support
  have hzero (j : Module.Free.ChooseBasisIndex k L) (hj : j ∉ s) :
      coefficientIntertwiner L A B b j f = 0 := by
    apply Subtype.ext
    apply bx.ext
    intro i
    change (e (f.1 (1 ⊗ₜ[k] bx i))) j = (0 : X →ₗ[k] Y) (bx i)
    rw [LinearMap.zero_apply]
    apply Finsupp.notMem_support_iff.mp
    intro hi
    exact hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
  let t : L ⊗[k] operatorIntertwiners A B :=
    ∑ j ∈ s, b j ⊗ₜ[k] coefficientIntertwiner L A B b j f
  refine ⟨t, Subtype.ext ?_⟩
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  suffices h : (operatorIntertwinersBaseChangeMap L A B t).1 (1 ⊗ₜ[k] x) =
      f.1 (1 ⊗ₜ[k] x) by
    have htensor : a • (1 ⊗ₜ[k] x : L ⊗[k] X) = a ⊗ₜ[k] x := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← htensor, map_smul, map_smul, h]
  apply tensor_eq_of_coeff_eq b
  intro j
  rw [tensorCoeff_operatorIntertwinersBaseChangeMap]
  change (tensorCoeff b j (operatorIntertwiners A B) t : X →ₗ[k] Y) x =
    (coefficientIntertwiner L A B b j f : X →ₗ[k] Y) x
  congr 2
  simp only [t, map_sum, tensorCoeff_tmul, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro l _ hl
      simp [hl]
  · rw [Finset.sum_eq_zero]
    · exact (hzero j hj).symm
    · intro l hl
      have hlj : l ≠ j := fun h => hj (h ▸ hl)
      simp [hlj]

/-- The canonical extension of scalars for the space of intertwiners is an isomorphism when the
source is finite-dimensional, even for an infinite family of operator pairs. -/
def operatorIntertwinersBaseChangeEquiv [Module.Finite k X] :
    L ⊗[k] operatorIntertwiners A B ≃ₗ[L]
      operatorIntertwiners (fun i => (A i).baseChange L) (fun i => (B i).baseChange L) :=
  LinearEquiv.ofBijective (operatorIntertwinersBaseChangeMap L A B)
    ⟨operatorIntertwinersBaseChangeMap_injective L A B,
      operatorIntertwinersBaseChangeMap_surjective L A B⟩

end Langlands
