import Langlands.BaseChange.Unitary.SimilitudeEtaleCycle
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.SuppliedPadicExtension
import Langlands.Global.Factors.GLPoleRegionTransport

/-! # The unramified p-adic field tower of a coefficient cycle -/

noncomputable section

set_option autoImplicit false

open Topology Langlands.CharZeroLocalField
open scoped WithZero

namespace Langlands.BaseChange.Unitary.UnramifiedEtaleCoordinates.Cycle

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {E : UnramifiedEtaleCoordinates F} {σ : E.L ≃ₐ[F] E.L}
  {l : ℕ} (A : E.Cycle σ l)

local notation "K" => CharZeroLocalField.padicField F
local notation "p" => CharZeroLocalField.residueChar F

private local instance : Algebra (Padic p) F := CharZeroLocalField.padicAlgebra F
private local instance : FiniteDimensional (Padic p) F := CharZeroLocalField.finiteDimensional F

private local instance componentPadicAlgebra : Algebra (Padic p) (E.B A.index) :=
  ((algebraMap F (E.B A.index)).comp (CharZeroLocalField.padicEmbedding F)).toAlgebra

private local instance componentPadicTower : IsScalarTower (Padic p) F (E.B A.index) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance componentPadicFinite : FiniteDimensional (Padic p) (E.B A.index) :=
  FiniteDimensional.trans (Padic p) F (E.B A.index)

/-- The reference component with p-adic scalars inherited from the base field. -/
def fieldPadic : PadicField p :=
  PadicField.ofField (E.B A.index)

/-- The given scalar embedding of the base into the reference component. -/
abbrev fieldAlgebra : Algebra (K).Carrier A.fieldPadic.Carrier :=
  inferInstanceAs (Algebra F (E.B A.index))

/-- The p-adic algebra structure of the base and of the reference component form a tower. -/
theorem isScalarTower_fieldPadic :
    letI := A.fieldAlgebra
    IsScalarTower (Padic p) (K).Carrier A.fieldPadic.Carrier :=
  componentPadicTower A

/-- The supplied topology and valuation on the reference component. -/
def fieldPadicData : A.fieldPadic.TopologicalData := by
  let : Algebra (K).Carrier (E.B A.index) := A.fieldAlgebra
  let : IsScalarTower (Padic p) (K).Carrier (E.B A.index) := A.isScalarTower_fieldPadic
  let : FiniteDimensional (K).Carrier (E.B A.index) := inferInstanceAs (FiniteDimensional F (E.B A.index))
  exact Langlands.LocalField.suppliedPadicExtension (F := K)
    (CharZeroLocalField.topologicalData F) (E.B A.index) (E.continuous_componentAlgebraMap A.index)

theorem fieldPadicData_topology :
    A.fieldPadicData.topology = (inferInstance : TopologicalSpace (E.B A.index)) := rfl

theorem fieldPadicData_valuativeRel :
    A.fieldPadicData.valuativeRel = (inferInstance : ValuativeRel (E.B A.index)) := rfl

theorem fieldPadicData_toLocalFieldData :
    A.fieldPadicData.toLocalFieldData = E.localData A.index := rfl

theorem fieldPadic_unramified :
    A.fieldPadic.canonicalTopologicalData.ramificationIndex =
      (K).canonicalTopologicalData.ramificationIndex := by
  rw [← A.fieldPadicData.eq_canonicalTopologicalData, ← (CharZeroLocalField.topologicalData F).eq_canonicalTopologicalData]
  have h := E.unramified A.index (p : F)
  rw [map_natCast] at h
  exact congrArg (fun z : ℤᵐ⁰ => (-WithZero.log z).toNat) h

end Langlands.BaseChange.Unitary.UnramifiedEtaleCoordinates.Cycle
