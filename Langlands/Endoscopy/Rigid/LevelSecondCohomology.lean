import Langlands.Endoscopy.Rigid.LevelNonarchimedean
import Langlands.Endoscopy.Rigid.LevelArchimedean

/-! # `H²(Γ, u_{E/F,n})` by the pairing with invariant characters

`levelSecondCohomology` proves `LevelSecondCohomologyStatement` by cases on the local invariant:
the nonarchimedean case is in `Langlands.Endoscopy.Rigid.LevelNonarchimedean`, the archimedean
case in `Langlands.Endoscopy.Rigid.LevelArchimedean`. -/

namespace Langlands.Endoscopy.Rigid

universe u

/-- **Kaletha, Theorem 3.1, levelwise.** `H²(Γ, u_{E/F,n})` is detected by the pairing with the
invariant characters `a · N_{E/F}`, and every `q ∈ ℚ/ℤ` killed by `gcd(n, [E : F])` is the
invariant of the push-forward of a `2`-cocycle along `(n/d) · N_{E/F}`. -/
theorem levelSecondCohomology : LevelSecondCohomologyStatement.{u} := by
  intro F K _ _ _ _ inv hinv i
  cases hinv with
  | nonarchimedean v t hF h0 =>
    let := v
    let := t
    have := hF
    have := h0
    exact ⟨fun c hc => isTwoCoboundary_iff_levelCharacter i hc,
      fun q hq => exists_hasInvariant_levelCharacter i q hq⟩
  | archimedean hF => exact levelSecondCohomology_archimedean hF i

end Langlands.Endoscopy.Rigid
