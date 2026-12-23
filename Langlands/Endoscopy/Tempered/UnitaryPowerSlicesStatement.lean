import Langlands.Endoscopy.Tempered.MatrixPowerSlicesStatement
import Langlands.Endoscopy.Generic.UnitaryOrbit

/-! # Power frames and regular slices in quasi-split unitary type -/

noncomputable section
namespace Langlands.Endoscopy.UnitaryRegular
open Generic QuasiSplitUnitary Tempered Tempered.TraceCartan
open scoped Matrix.Norms.Elementwise

universe i o k

/-- Twist the even powers of a skew-adjoint matrix by the chosen square root of `a`. -/
def unitaryPowerWeight {F : Type} [Field F] (a : Fˣ) (j : ℕ) : Extension a :=
  if Even j then ⟨0, 1⟩ else 1

/-- The twisted powers give centralizer frames and regular orbital slices
for the rational half-trace invariants at maximal-index nilpotents. -/
def UnitaryPowerSlicesStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalGalois.localNormedField F
    letI := LocalGalois.localNormedField_complete F
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    letI := LocalField.FiniteExtension.normedAlgebra F (Extension a)
    letI := unitaryAdjoint a n
    PowerSliceData.{i,o,k} (groupOf (conjugation a) n) (lieSpace a n)
      (fun x => ∀ l : ℕ, x.val ^ l = 0 ↔ n ≤ l) ((2 : F)⁻¹ • Algebra.trace F (Extension a))
      (fun j : Fin n => unitaryPowerWeight a j.val) Fin.val (n * (n-1))

end Langlands.Endoscopy.UnitaryRegular
