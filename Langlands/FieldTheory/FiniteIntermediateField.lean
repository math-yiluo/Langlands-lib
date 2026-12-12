import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Finite extensions inside an algebraic closure -/

namespace Langlands

/-- Every positive degree is realized by a finite intermediate field in an
algebraically closed extension of a finite field. -/
theorem exists_finiteIntermediateField_finrank {F Ω : Type*}
    [Field F] [Finite F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    {d : ℕ} (hd : 0 < d) :
    ∃ L : IntermediateField F Ω, Finite L ∧ Module.finrank F L = d := by
  let p := ringChar F
  let _ : Fact p.Prime := ⟨CharP.prime_ringChar F⟩
  let _ : NeZero d := ⟨hd.ne'⟩
  let E := FiniteField.Extension F p d
  let f : E →ₐ[F] Ω := IsAlgClosed.lift
  let e := f.equivFieldRange
  exact ⟨f.fieldRange, Finite.of_injective e.symm e.symm.injective,
    e.toLinearEquiv.finrank_eq.symm.trans (FiniteField.finrank_extension F p d)⟩

end Langlands
