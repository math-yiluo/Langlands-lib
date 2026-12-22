import Langlands.Endoscopy.Weighted.ContractedAdNilpotence
import Langlands.LinearAlgebra.CorootLengthPrime

/-! # Coroot square lengths under Waldspurger's prime condition

For a reduced finite root datum whose character lattice is free of rank at most `N` and a prime
`p` with `WaldspurgerGood N p`, no coroot square length `(α^∨, α^∨) = ∑_β ⟨β, α^∨⟩²` is
divisible by `p` (`not_dvd_corootForm_coroot`); equivalently it does not vanish in a field of
characteristic `p` (`intCast_corootForm_coroot_ne_zero`).
-/

noncomputable section

open RootPairing

namespace Langlands.Endoscopy.Weighted.WaldspurgerCorootLength

variable {J M N : Type*} [Fintype J] [AddCommGroup M] [AddCommGroup N]

/-- **Coroot square lengths are prime to a Waldspurger-good prime.** -/
theorem not_dvd_corootForm_coroot {Nmax p : ℕ} (hg : WaldspurgerGood Nmax p)
    [Module.Free ℤ M] [Module.Finite ℤ M] (P : RootDatum J M N) [P.IsReduced]
    (hn : Module.finrank ℤ M ≤ Nmax) (i : J) :
    ¬ (p : ℤ) ∣ P.CorootForm (P.coroot i) (P.coroot i) := by
  let e : N ≃ₗ[ℤ] Module.Dual ℤ M := P.toLinearMap.flip.toPerfPair
  have : Module.Free ℤ N := Module.Free.of_equiv e.symm
  have : Module.Finite ℤ N := Module.Finite.equiv e.symm
  have hN : Module.finrank ℤ N ≤ Nmax := by
    rw [← Module.finrank_of_isPerfPair P.toLinearMap]
    exact hn
  exact Langlands.LinearAlgebra.CorootLengthPrime.not_dvd_corootForm_coroot hg.1
    (fun c => ContractedAdNilpotence.three_mul_coxeterBound_lt hg P.flip c hN
      (Module.finBasis ℤ N).equivFun) i

/-- **Coroot square lengths do not vanish in a field of Waldspurger-good characteristic.** -/
theorem intCast_corootForm_coroot_ne_zero {k : Type*} [Field k] {Nmax : ℕ}
    (hg : WaldspurgerGood Nmax (ringChar k)) [Module.Free ℤ M] [Module.Finite ℤ M]
    (P : RootDatum J M N) [P.IsReduced] (hn : Module.finrank ℤ M ≤ Nmax) (i : J) :
    ((P.CorootForm (P.coroot i) (P.coroot i) : ℤ) : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k (ringChar k)]
  exact not_dvd_corootForm_coroot hg P hn i

end Langlands.Endoscopy.Weighted.WaldspurgerCorootLength
