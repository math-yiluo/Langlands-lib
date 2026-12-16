import Langlands.Endoscopy.Parameter.UnitaryExtension
import Langlands.Endoscopy.Parameter.UnitaryExtensionGram
import Langlands.Endoscopy.Parameter.UnitaryExtensionReconstruction
import Langlands.Endoscopy.Parameter.ParityMatrix

/-!
# The image of ordinary unitary restriction

The substitutions `A = Φ C⁻¹` and `C = A⁻¹ Φ` identify the lift relations with
matrix parity in the untwisted case of Mok's Lemma 2.2.1.
-/

namespace Langlands.Endoscopy.Parameter.UnitaryExtension

open Matrix Shimura.KottwitzDual

/-- A representation extends exactly when it has parity `(-1)^(N-1)` in either convention. -/
theorem extension : ExtensionStatement := by
  intro W _ H l N hN ρ
  have hmatrix : Extendible l.index ρ ↔ HasMatrixParity l.data ρ ((-1 : ℂ) ^ (N - 1)) := by
    have lift := (reconstruction W H l N hN).1 ρ
    constructor
    · rintro ⟨s, hs⟩
      let C := (s.hom l.c).left
      have hC := (lift C).mpr ⟨s, hs, rfl⟩
      exact ⟨neg_one_pow_eq_or ℂ (N - 1), signedAntidiagonalUnit N ℂ * C⁻¹,
        (gram W H l N hN ρ C).mp hC⟩
    · rintro ⟨_, A, hA⟩
      obtain ⟨C, rfl⟩ : ∃ C : GL (Fin N) ℂ, A = signedAntidiagonalUnit N ℂ * C⁻¹ :=
        ⟨A⁻¹ * signedAntidiagonalUnit N ℂ, by
          rw [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩
      obtain ⟨s, hs, _⟩ := (lift C).mp ((gram W H l N hN ρ C).mpr hA)
      exact ⟨s, hs⟩
  exact ⟨hmatrix, hmatrix.trans (parityMatrix H l.data N ρ _).symm⟩

end Langlands.Endoscopy.Parameter.UnitaryExtension
