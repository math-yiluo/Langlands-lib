import Langlands.Algebra.BaseChangeElementCentralizer
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Scalar-extended centralizers of units -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.CentralSimple

variable {F : Type*} [CommRing F] {A : Type*} [Ring A] [Algebra F A]

private theorem mem_centralizer_singleton_unit_iff (a x : Aˣ) :
    x ∈ Subgroup.centralizer ({a} : Set Aˣ) ↔ x.val ∈ Subalgebra.centralizer F {a.val} := by
  simp only [Subgroup.mem_centralizer_iff, Subalgebra.mem_centralizer_iff,
    Set.mem_singleton_iff, forall_eq]
  refine ⟨congrArg Units.val, fun h => ?_⟩
  apply Units.ext
  exact h

/-- The centralizer of a unit consists of the units of the centralizer algebra. -/
def elementCentralizerUnits (a : Aˣ) :
    (Subalgebra.centralizer F {a.val})ˣ ≃* Subgroup.centralizer ({a} : Set Aˣ) := by
  let S := (Subalgebra.centralizer F {a.val}).toSubmonoid
  have h : S.units = Subgroup.centralizer ({a} : Set Aˣ) := by
    ext x
    constructor
    · intro hx
      exact (mem_centralizer_singleton_unit_iff (F := F) a x).mpr hx.1
    · intro hx
      have hi : x⁻¹ ∈ Subgroup.centralizer ({a} : Set Aˣ) := Subgroup.inv_mem _ hx
      exact ⟨(mem_centralizer_singleton_unit_iff (F := F) a x).mp hx,
        (mem_centralizer_singleton_unit_iff (F := F) a x⁻¹).mp hi⟩
  exact S.unitsEquivUnitsType.symm.trans (MulEquiv.subgroupCongr h)

@[simp]
theorem elementCentralizerUnits_val (a : Aˣ) (x : (Subalgebra.centralizer F {a.val})ˣ) :
    (elementCentralizerUnits a x).val =
      Units.map (Subalgebra.centralizer F {a.val}).val.toMonoidHom x := by
  apply Units.ext
  rfl

variable (R : Type*) [CommRing R] [Algebra F R]

/-- The unit obtained by scalar extension of the original unit. -/
def extendUnit (a : Aˣ) : (R ⊗[F] A)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : A →ₐ[F] R ⊗[F] A).toMonoidHom a

variable [Module.Flat F R]

/-- The units of the extended centralizer algebra are exactly the units
commuting with the original unit in the extended algebra. -/
def baseChangeElementCentralizerUnits (a : Aˣ) :
    (R ⊗[F] Subalgebra.centralizer F {a.val})ˣ ≃*
      Subgroup.centralizer ({extendUnit R a} : Set (R ⊗[F] A)ˣ) :=
  (Units.mapEquiv (baseChangeElementCentralizer R a.val).toRingEquiv.toMulEquiv).trans
    (elementCentralizerUnits (extendUnit R a))

@[simp]
theorem baseChangeElementCentralizerUnits_val (a : Aˣ)
    (x : (R ⊗[F] Subalgebra.centralizer F {a.val})ˣ) :
    (baseChangeElementCentralizerUnits R a x).val =
      Units.map (Algebra.TensorProduct.map (AlgHom.id R R)
        (Subalgebra.centralizer F {a.val}).val).toMonoidHom x := by
  apply Units.ext
  change (baseChangeElementCentralizer R a.val x.val).val =
    Algebra.TensorProduct.map (AlgHom.id R R) (Subalgebra.centralizer F {a.val}).val x.val
  exact baseChangeElementCentralizer_val R a.val x.val

/-- The unit inclusion commutes with scalar extension of an original centralizer unit. -/
theorem baseChangeElementCentralizerUnits_extend (a : Aˣ)
    (x : (Subalgebra.centralizer F {a.val})ˣ) :
    (baseChangeElementCentralizerUnits (F := F) R a (extendUnit (F := F) R x)).val =
      extendUnit (F := F) R (elementCentralizerUnits (F := F) a x).val := by
  apply Units.ext
  rfl

@[simp]
theorem baseChangeElementCentralizerUnits_scalar (a : Aˣ) (z : Rˣ) :
    (baseChangeElementCentralizerUnits (F := F) R a
      (Units.map (algebraMap R (R ⊗[F] Subalgebra.centralizer F {a.val})).toMonoidHom z)).val =
      Units.map (algebraMap R (R ⊗[F] A)).toMonoidHom z := by
  rw [baseChangeElementCentralizerUnits_val]
  apply Units.ext
  exact (Algebra.TensorProduct.map (AlgHom.id R R) (Subalgebra.centralizer F {a.val}).val).commutes z.val

end Langlands.CentralSimple
