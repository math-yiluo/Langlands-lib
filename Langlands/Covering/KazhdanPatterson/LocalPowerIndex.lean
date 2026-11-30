import Langlands.Covering.KazhdanPatterson.DeterminantPowerProduct
import Langlands.Covering.KazhdanPatterson.PullbackSplittings
import Langlands.Group.GL.LocalFieldTopology
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.GaloisCohomology.Local.Arithmetic.Uniqueness

/-! # Open finite-index determinant-power subgroups over a local field -/

namespace Langlands.KazhdanPatterson

open Topology

universe u

section ValuationField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (e : ℕ) (he : (e : F) ≠ 0)

include he in
/-- Powers preserve the identity neighborhood filter in the valued topology of `GL`, for the
Library norm `Langlands.GaloisCohomology.Local.nontriviallyNormedField`. -/
theorem localFieldPowerMapOpenAtOne_generalLinear (m : ℕ) : PowerMapOpenAtOne (GeneralLinear m F) e := by
  let : NontriviallyNormedField F := Langlands.GaloisCohomology.Local.nontriviallyNormedField F
  have : CompleteSpace F := Langlands.GaloisCohomology.Local.completeSpace_nontriviallyNormedField F
  exact powerMapOpenAtOne_generalLinear m e he

/-- The unit power subgroup, open by `Langlands.GaloisCohomology.Local.isOpen_range_powMonoidHom`. -/
noncomputable def localFieldUnitPowers : OpenSubgroup Fˣ :=
  ⟨(powMonoidHom (α := Fˣ) e).range, Langlands.GaloisCohomology.Local.isOpen_range_powMonoidHom he⟩

@[simp]
theorem localFieldUnitPowers_toSubgroup :
    (localFieldUnitPowers e he).toSubgroup = (powMonoidHom (α := Fˣ) e).range := rfl

/-- The inverse image of the open power subgroup under the determinant. -/
noncomputable def determinantPowerOpenSubgroup (m : ℕ) : OpenSubgroup (GeneralLinear m F) :=
  (localFieldUnitPowers e he).comap GeneralLinear.determinant
    (GeneralLinear.determinantContinuous (R := F)).continuous

@[simp]
theorem determinantPowerOpenSubgroup_toSubgroup (m : ℕ) :
    (determinantPowerOpenSubgroup e he m).toSubgroup = determinantPowerSubgroup e m F := rfl

include he in
/-- The determinant-power subgroup of each block has finite index. -/
theorem determinantPowerSubgroup_finiteIndex (m : ℕ) : (determinantPowerSubgroup e m F).FiniteIndex := by
  let : (powMonoidHom (α := Fˣ) e).range.FiniteIndex :=
    Langlands.GaloisCohomology.Local.finiteIndex_range_powMonoidHom he
  exact inferInstanceAs (((powMonoidHom (α := Fˣ) e).range.comap GeneralLinear.determinant).FiniteIndex)

end ValuationField
end Langlands.KazhdanPatterson
