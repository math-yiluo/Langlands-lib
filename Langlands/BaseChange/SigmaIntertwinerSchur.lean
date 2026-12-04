import Langlands.BaseChange.TwistedCharacter
import Langlands.Representation.Smooth.Schur.Proof

/-! # Schur's lemma for sigma-intertwiners

Two sigma-intertwiners of an irreducible admissible representation differ by a nonzero
scalar. See `SigmaIntertwinerSchur.md`.
-/

noncomputable section

universe uF uE uW

set_option autoImplicit false

namespace Langlands.BaseChange

open JacquetLanglands

section Intertwiners

variable {F : Type uF} [CommRing F] {E : Type uE} [CommRing E] [Algebra F E]
  [TopologicalSpace E] {n : ℕ} {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {σ : E ≃ₐ[F] E} {P : Representation ℂ (GeneralLinear n E) W}

/-- Two sigma-intertwiners of an irreducible admissible representation
differ by a nonzero scalar. -/
theorem SigmaIntertwiner.exists_smul_toLinearMap
    (A A' : SigmaIntertwiner σ n P) (hP : IsAdmissible P) (hI : P.IsIrreducible) :
    ∃ a : ℂ, a ≠ 0 ∧ A'.toLinearMap = a • A.toLinearMap := by
  let C := (A'.trans A.symm).toIntertwiningMap
  obtain ⟨a, ha, _⟩ := admissibleSchur_scalarEndomorphism P hP hI C
  have hEq : A'.toLinearMap = a • A.toLinearMap := by
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun f : P.IntertwiningMap P => f x) ha
    change A.symm (A' x) = a • x at hx
    change A' x = a • A x
    calc
      A' x = A (A.symm (A' x)) := (A.toLinearEquiv.apply_symm_apply _).symm
      _ = A (a • x) := congrArg A.toLinearEquiv hx
      _ = a • A x := A.toLinearEquiv.map_smul a x
  refine ⟨a, ?_, hEq⟩
  intro ha0
  let := hI
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n E)) P.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  apply hx
  apply A'.toLinearEquiv.injective
  change A'.toLinearMap x = A'.toLinearMap 0
  simp only [hEq, ha0, zero_smul, LinearMap.zero_apply]

end Intertwiners

end Langlands.BaseChange
