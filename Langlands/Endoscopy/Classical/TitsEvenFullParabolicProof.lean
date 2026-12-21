import Langlands.Endoscopy.Classical.TitsEvenFull

/-! # Parabolic decompositions of the full even orthogonal group -/

namespace Langlands.Endoscopy.ClassicalTits.Even

open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel SelfDualBlocks
open scoped Langlands.PadicField.CanonicalLocalField

universe u

variable {F : Type u} [Field F] [NeZero (2 : F)] {m : ℕ} {d : Fˣ}

/-- The full group consists of all fixed points of the twisted inverse transpose. -/
theorem fullPoints.mem_iff_twist (g : GeneralLinear (SplitBC.size .sp (m + 1)) F) :
    g ∈ fullPoints m d ↔ SelfDualBlocks.twist (gramUnit m d) g = g := by
  rw [fullPoints, UnitaryGroup.mem_ofForm_iff, twist_eq_self_iff]
  rfl

/-- In flag coordinates the Gram matrix reverses the labels, with no auxiliary
restriction on the fixed points. -/
theorem fullIsFormGroup (s : StandardFlag m d) :
    IsFormGroup (SplitBC.cutLabel .sp (cells s)) (flagGram s)
      (Aubert.General.conjugateSubgroup (basis s)⁻¹ (fullPoints m d)) ⊤ where
  monotone := SplitBC.cutLabel_monotone _
  reversing := flagGram_isReversing s
  mem_iff x := by
    rw [Aubert.General.mem_conjugateSubgroup, inv_inv, fullPoints.mem_iff_twist, twist_conj,
      mul_left_inj, mul_right_inj, ← transportedGram_basis s]
    exact (and_iff_left (Subgroup.mem_top x)).symm
  unipotent_le := le_top
  opposite_le := le_top

/-- The block parabolic in the full group splits over its closed unipotent radical. -/
theorem fullParabolicStatement : FullParabolicStatement.{u} := by
  intro p hp F m d s
  let t := stableFlag s
  let b := shape (SplitBC.cutLabel .sp (cells t))
  constructor
  · exact GenericIntertwining.CellCriteria.semidirect_comap
      (b.generalSemidirectDecomposition.conjugate (basis t))
      (factorClosed_conj (basis t) (fullIsFormGroup t).factorClosed_levi)
  · exact (Aubert.General.isClosed_conjugateSubgroup (basis t)
      (b.isClosed_unipotentSubgroup F.Carrier)).preimage continuous_subtype_val

end Langlands.Endoscopy.ClassicalTits.Even
