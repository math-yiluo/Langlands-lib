import Langlands.BaseChange.CentralTestNorm
import Langlands.Representation.Hecke.CentralCharacterTest

/-! # The upper central character for local base change -/

noncomputable section

namespace Langlands.BaseChange

open Hecke LocalClassField

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : PadicField.{v} p}
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]
  (T : F.TopologicalData) (S : E.TopologicalData) {n : ℕ} (hn : 0 < n)

/-- Pull the lower smooth unitary character back to the full upper scalar center. -/
def upperCentralCharacter :
    letI := T.topology
    letI := S.topology
    SmoothUnitaryCharacter (scalarNormSubgroup n F.Carrier E.Carrier) →
      SmoothUnitaryCharacter (Subgroup.center (GeneralLinear n E.Carrier)) :=
  letI := T.topology
  letI := S.topology
  fun ω => ω.comp (scalarCenterNorm T S hn)

/-- The upper character of any central matrix is the lower character of its scalar norm. -/
@[simp]
theorem upperCentralCharacter_apply :
    letI := T.topology
    letI := S.topology
    ∀ (ω : SmoothUnitaryCharacter (scalarNormSubgroup n F.Carrier E.Carrier))
      (z : Subgroup.center (GeneralLinear n E.Carrier)),
      upperCentralCharacter T S hn ω z = ω (scalarCenterNorm T S hn z) :=
  fun _ _ => rfl

/-- On the scalar matrix of an upper unit, the pullback evaluates at the scalar
matrix of its field norm in the lower norm subgroup. -/
theorem upperCentralCharacter_apply_scalar (a : E.Carrierˣ) :
    letI := T.topology
    letI := S.topology
    ∀ ω : SmoothUnitaryCharacter (scalarNormSubgroup n F.Carrier E.Carrier),
      upperCentralCharacter T S hn ω (GeneralLinear.scalarToCenter a) =
        ω ⟨GeneralLinear.scalar (normUnits F.Carrier E.Carrier a),
          ⟨_, ⟨a, rfl⟩, rfl⟩⟩ := by
  intro ω
  exact congrArg (fun z => ω z) (Subtype.ext (scalarCenterNorm_apply_scalar T S hn a))

end Langlands.BaseChange
