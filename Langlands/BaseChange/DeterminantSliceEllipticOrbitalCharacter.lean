import Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterReduction
import Langlands.BaseChange.ProperInducedVanishingOrbital
import Langlands.BaseChange.EllipticPseudoCoefficientOrbital

/-!
# The simple local trace formula for pseudo-coefficients normalized on determinant slices

`determinantSliceEllipticOrbitalCharacter` proves `DeterminantSliceEllipticOrbitalCharacterStatement`:
for a pseudo-coefficient `f` of an irreducible admissible square-integrable representation `π` of
`GL_n(F)` that satisfies clauses (a), (b) and (n) of
`DeterminantSlicePseudoCoefficientExistenceStatement`, and a regular elliptic `γ` with
`|det γ| = 1`, the orbital integral of `f` at `γ` is a positive constant times the complex
conjugate of the character value `Θ_π(γ)` (Henniart–Lemaire 2011, II.4.10, Lemme 1, with II.5.14,
Proposition 2).

The proof inserts `properInducedVanishingOrbital` (the descent statement giving ellipticity) and
`ellipticPseudoCoefficientOrbital` (the simple local trace formula in central-average form) into
`determinantSliceEllipticOrbitalCharacter_reduction`. See the paired Markdown.
-/

namespace Langlands.BaseChange

universe u uV

/-- **Simple local trace formula for pseudo-coefficients normalized on determinant slices**
(Henniart–Lemaire 2011, II.4.10, Lemme 1, with II.5.14, Proposition 2). -/
theorem determinantSliceEllipticOrbitalCharacter :
    DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV} :=
  determinantSliceEllipticOrbitalCharacter_reduction properInducedVanishingOrbital.{u, u, uV}
    ellipticPseudoCoefficientOrbital.{u, uV}

end Langlands.BaseChange
