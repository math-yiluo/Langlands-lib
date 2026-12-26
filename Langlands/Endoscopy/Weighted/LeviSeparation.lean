import Langlands.Endoscopy.Weighted.LeviRootDiagram
import Langlands.Endoscopy.Weighted.LogGermRigidity

/-! # One direction for separating constants on a Levi center -/

noncomputable section
open Langlands.CharZeroLocalField
namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm
universe e t

/-- One integral direction gives a common factor and unit exponents for all
nonzero restricted roots. Positive logarithmic products separate from constants. -/
def LeviSeparationStatement : Prop :=
  ∀ (ι I : Type) [Fintype ι] [SemilatticeSup ι] [OrderBot ι] [OrderTop ι] [Fintype I]
    (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : LeviSpaces ι E) (C : LeviRootCoordinates D I)
    (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    5 < residueChar F → C.row.R.card < residueChar F →
    (∃ (w : I → ℤ) (d : ℤ), d ≠ 0 ∧ ∀ α ∈ C.characters, ∃ m : ℤ,
      ¬ (residueChar F : ℤ) ∣ m ∧ ∑ i, α i * w i = d * m) ∧
    SeparatesConstants F C.characters

end Langlands.Endoscopy.Weighted.Unramified
