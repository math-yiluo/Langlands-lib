import Langlands.Endoscopy.Parameter.UnitaryExtensionLine
import Langlands.Endoscopy.Parameter.UnitaryExtensionTwistedImage

/-! # Ordinary and twisted restriction on the cyclic quartic line -/

namespace Langlands.Endoscopy.Parameter.UnitaryExtension.CyclicFour

open Matrix

/-- On a line, ordinary extension forces the lift square to act trivially. -/
private theorem square_eq_one {ρ : H →* GL (Fin 1) ℂ} (h : Extendible lift.index ρ) :
    ρ lift.data.d = 1 := by
  obtain ⟨_, A, _, hA⟩ := (extension W H lift 1 (by decide) ρ).1.mp h
  have ht : A.valᵀ = A.val := by
    ext i j
    rw [Subsingleton.elim i j]
    rfl
  rw [ht, Nat.sub_self, pow_zero, one_smul] at hA
  apply mul_left_cancel (a := A)
  rw [mul_one]
  exact Units.ext hA.symm

/-- The trivial restriction has positive parity. Its twist has negative parity and
cannot be the ordinary restriction of any section. -/
theorem line : LineStatement := by
  have hres : trivialSection.restrict = 1 := rfl
  have hext : Extendible lift.index trivialSection.restrict := ⟨trivialSection, rfl⟩
  have ordinary := extension W H lift 1 (by decide) trivialSection.restrict
  have htw : characterTwist trivialSection.restrict chi = lineRepresentation chi := by
    apply MonoidHom.ext
    intro h
    rw [hres]
    exact mul_one (GeneralLinearGroup.scalar (Fin 1) (chi h))
  refine ⟨hres, ?_, ordinary.2.mp hext, ?_, htw, ?_, ?_⟩
  · simp [Relations]
  · simpa using ordinary.1.mp hext
  · have twisted := twistedImage W H lift 1 (by decide) chi (-1) (Or.inr rfl)
      chi_conj chi_square (lineRepresentation chi)
    simpa using twisted.1.mp ⟨trivialSection, htw⟩
  · intro h
    have h00 := congrArg (fun M : GL (Fin 1) ℂ => M.val 0 0) (square_eq_one h)
    norm_num [lineRepresentation, Matrix.scalar_apply, chi_square] at h00

end Langlands.Endoscopy.Parameter.UnitaryExtension.CyclicFour
