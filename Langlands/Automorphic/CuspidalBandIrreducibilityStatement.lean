import Langlands.Automorphic.CuspidalHilbertAdelicCompletion
import Langlands.Representation.Archimedean.StandardModule
import Langlands.Representation.Unitary.IrreducibleIntertwining

/-! # Irreducibility of the cuspidal determinant-band completion -/

noncomputable section

set_option autoImplicit false

open NumberField Langlands.Global

namespace Langlands.Automorphic.OperatorDeterminantSlice

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

private local instance : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance (S : OperatorRealization F n) : AddCommGroup S.Space := Submodule.addCommGroup _

/-- The actual adelic action on the completion of the supplied determinant-band form
has only the two trivial closed invariant subspaces and has nonzero carrier. -/
def CuspidalBandIrreducibilityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (r : ℕ) (S : CuspidalOperatorRealization F r)
    (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
    (hb : ComputesBandInnerProduct S.realization b),
    Langlands.Analysis.IsIrreducibleSubrepresentation
      (Langlands.Archimedean.linearRepresentation (adelicCompletion S χ hχ hSχ b hb).action)
      (⊤ : Submodule ℂ b.finiteForm.HilbertCompletion)

end Langlands.Automorphic.OperatorDeterminantSlice
