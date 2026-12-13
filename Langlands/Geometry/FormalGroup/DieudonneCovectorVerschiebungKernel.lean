import Langlands.Geometry.FormalGroup.DieudonneCovectorPrimitives
import Mathlib.RingTheory.Bialgebra.Primitive

/-! # The Verschiebung kernel of primitive Witt covectors -/

noncomputable section

open scoped TensorProduct

universe u v

namespace Langlands.WittCovector.Full

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
variable (R : Type v) [CommRing R] [CharP R p] [Algebra k R]

local instance residueModule : Module (WittVector p k) R :=
  Module.compHom R (WittVector.constantCoeff (p := p))

private def firstStage : R →ₗ[WittVector p k] Stage p k R 0 where
  toFun x := WittVector.truncate 1 (WittVector.mk p fun _ => x)
  map_add' x y := by
    change WittVector.truncate 1 (WittVector.mk p fun _ => x + y) =
      WittVector.truncate 1 (WittVector.mk p fun _ => x) +
        WittVector.truncate 1 (WittVector.mk p fun _ => y)
    rw [← map_add]
    apply TruncatedWittVector.ext
    intro i
    have hi : (i : ℕ) = 0 := by omega
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, hi, WittVector.add_coeff_zero]
    rfl
  map_smul' a x := by
    change WittVector.truncate 1 (WittVector.mk p fun _ => a.coeff 0 • x) =
      WittVector.truncate 1 (WittVector.map (algebraMap k R) a) *
        WittVector.truncate 1 (WittVector.mk p fun _ => x)
    rw [Algebra.smul_def, ← map_mul]
    apply TruncatedWittVector.ext
    intro i
    have hi : (i : ℕ) = 0 := by omega
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, hi, WittVector.mul_coeff_zero,
      WittVector.map_coeff]
    rfl

/-- A coefficient regarded as the full covector supported in degree zero.
Its Witt scalar action factors through the residue field. -/
def single : R →ₗ[WittVector p k] Full p R :=
  ofEventuallyZeroLinear.comp ((ofStage p k R 0).comp (firstStage p k R))

@[simp]
theorem single_coeff (x : R) (i : ℕ) :
    (single p k R x).coeff i = if i = 0 then x else 0 := by
  change WittCovector.coeff p k R (ofStage p k R 0 (firstStage p k R x)) i = _
  rw [coeff_ofStage]
  by_cases hi : i = 0
  · subst i
    rfl
  · rw [ite_eq_right hi, dite_eq_right (by omega)]

theorem single_injective : Function.Injective (single p k R) := by
  intro x y h
  simpa only [single_coeff, ite_true] using congrArg (fun z : Full p R => z.coeff 0) h

@[simp]
theorem map_single {S : Type v} [CommRing S] [CharP S p] [Algebra k S]
    (f : R →ₐ[k] S) (x : R) :
    map f (single p k R x) = single p k S (f x) := by
  apply Full.ext
  intro i
  by_cases hi : i = 0 <;> simp only [map_coeff, single_coeff, hi, ite_true, ite_false, map_zero]

end Langlands.WittCovector.Full

namespace Langlands.DieudonneCovectors

variable (k : Type u) [Field k] (A : Type v) [CommRing A] [Bialgebra k A]

/-- The ordinary primitive elements in a coordinate bialgebra. -/
def primitiveElements : Submodule k A :=
  LinearMap.ker ((Bialgebra.comulAlgHom k A).toLinearMap -
    ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap +
      (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap))

theorem mem_primitiveElements_iff (x : A) :
    x ∈ primitiveElements k A ↔ Bialgebra.IsPrimitiveElem k x := by
  change CoalgebraStruct.comul (R := k) x - (x ⊗ₜ[k] (1 : A) + 1 ⊗ₜ[k] x) = 0 ↔ _
  rw [sub_eq_zero, Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul, add_comm]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP A p]

attribute [local instance] WittCovector.Full.residueModule

local instance primitiveElementsWittModule : Module (WittVector p k) (primitiveElements k A) :=
  Module.compHom _ (WittVector.constantCoeff (p := p))

local instance tensorCharP : CharP (A ⊗[k] A) p := bialgebraCharP p k _

theorem single_mem_primitives_iff (x : A) :
    WittCovector.Full.single p k A x ∈ primitives p k A ↔ x ∈ primitiveElements k A := by
  rw [mem_primitives_iff, WittCovector.Full.map_single, WittCovector.Full.map_single,
    WittCovector.Full.map_single, ← map_add]
  unfold primitiveElements
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, sub_eq_zero]
  exact (WittCovector.Full.single_injective p k (A ⊗[k] A)).eq_iff

private def singleToKernel :
    primitiveElements k A →ₗ[WittVector p k] LinearMap.ker (verschiebung p k A) where
  toFun x := ⟨⟨WittCovector.Full.single p k A x.val,
    (single_mem_primitives_iff k A p x.val).mpr x.property⟩, by
    apply Subtype.ext
    apply WittCovector.Full.ext
    intro i
    rw [verschiebung_val, WittCovector.Full.verschiebung_coeff, WittCovector.Full.single_coeff,
      ite_eq_right (Nat.succ_ne_zero i)]
    rfl⟩
  map_add' x y := Subtype.ext (Subtype.ext ((WittCovector.Full.single p k A).map_add x.val y.val))
  map_smul' a x := Subtype.ext (Subtype.ext ((WittCovector.Full.single p k A).map_smul a x.val))

/-- The Verschiebung kernel consists of the primitive covectors supported
in degree zero. It is identified with ordinary primitive elements. -/
def verschiebungKernelEquiv :
    primitiveElements k A ≃ₗ[WittVector p k] LinearMap.ker (verschiebung p k A) :=
  LinearEquiv.ofBijective (singleToKernel k A p) (by
    constructor
    · intro x y h
      apply Subtype.ext
      exact WittCovector.Full.single_injective p k A (congrArg (fun z => z.val.val) h)
    · intro x
      let a := x.val.val.coeff 0
      have ha : WittCovector.Full.single p k A a = x.val.val := by
        apply WittCovector.Full.ext
        intro i
        cases i with
        | zero => simp [a]
        | succ i =>
          have h : (verschiebung p k A x.val).val.coeff i = 0 :=
            congrArg (fun z : primitives p k A => z.val.coeff i) x.property
          rw [verschiebung_val, WittCovector.Full.verschiebung_coeff] at h
          rw [WittCovector.Full.single_coeff, ite_eq_right (Nat.succ_ne_zero i), h]
      have hprim : a ∈ primitiveElements k A :=
        (single_mem_primitives_iff k A p a).mp (ha.symm ▸ x.val.property)
      exact ⟨⟨a, hprim⟩, Subtype.ext (Subtype.ext ha)⟩)

@[simp]
theorem verschiebungKernelEquiv_symm_val (x : LinearMap.ker (verschiebung p k A)) :
    ((verschiebungKernelEquiv k A p).symm x).val = x.val.val.coeff 0 := by
  obtain ⟨y, rfl⟩ := (verschiebungKernelEquiv k A p).surjective x
  rw [LinearEquiv.symm_apply_apply]
  change y.val = (WittCovector.Full.single p k A y.val).coeff 0
  simp

end Langlands.DieudonneCovectors
