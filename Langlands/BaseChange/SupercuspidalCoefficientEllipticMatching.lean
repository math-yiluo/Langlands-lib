import Langlands.BaseChange.SupercuspidalCoefficientEllipticMatchingReduction
import Langlands.BaseChange.SupercuspidalCoefficientEllipticOrbital
import Langlands.BaseChange.SupercuspidalWindowCoefficientCuspForm
import Langlands.BaseChange.SupercuspidalWindowSchurOrthogonality

/-!
# Elliptic matching of cut-off supercuspidal coefficients

This module proves `SupercuspidalCoefficientEllipticMatchingStatement` at all four universe
parameters: for a cyclic extension `E/F` of nonarchimedean local fields of characteristic zero
with generator `σ`, irreducible supercuspidal representations `τ` of `GL_n(E)` (with an
isomorphism `A` of `τ` onto `τ^σ`) and `π` of `GL_n(F)` whose characters satisfy
`Θ_τ^{A⁻¹}(δ⁻¹) = c Θ_π(γ⁻¹)`, `c ≠ 0`, at the associated pairs `(δ, γ)` with `γ` regular
elliptic, there are cusp forms `φ` on `GL_n(E)` and `f` on `GL_n(F)` that concord at these
pairs, with `f` zero at the regular elliptic elements that are not norms and
`tr(τ(φ) ∘ A) ≠ 0`.

The proof applies `supercuspidalCoefficientEllipticMatchingReduction` to the theorems
`supercuspidalWindowCoefficientCuspForm`, `supercuspidalWindowSchurOrthogonality` and
`supercuspidalCoefficientEllipticOrbital`, each once for `E` over `F` and once for `F` over
itself. See the paired Markdown.
-/

namespace Langlands.BaseChange

universe u v uV uW

/-- Elliptic matching of cut-off supercuspidal matrix coefficients (Henniart–Lemaire 2011,
II.4.10 and II.6.3–II.6.4): under the character identity `Θ_τ^{A⁻¹}(δ⁻¹) = c Θ_π(γ⁻¹)` with
`c ≠ 0` at the associated pairs `(δ, γ)` with `γ` regular elliptic, there are Schwartz–Bruhat
functions `φ` on `GL_n(E)` and `f` on `GL_n(F)` with vanishing constant terms that concord at
these pairs, with `f` zero at the regular elliptic elements that are not norms and
`tr(τ(φ) ∘ A) ≠ 0`. The premises of the reduction are used at the universes `{u, v, uW}`
(the extension `E : Type v`, the space of `τ` in `Type uW`) and `{u, u, uV}` (the field
`F : Type u` over itself, the space of `π` in `Type uV`). -/
theorem supercuspidalCoefficientEllipticMatching :
    SupercuspidalCoefficientEllipticMatchingStatement.{u, v, uV, uW} :=
  supercuspidalCoefficientEllipticMatchingReduction.{u, v, uV, uW}
    supercuspidalWindowCoefficientCuspForm.{u, v, uW}
    supercuspidalWindowCoefficientCuspForm.{u, u, uV}
    supercuspidalWindowSchurOrthogonality.{u, v, uW}
    supercuspidalWindowSchurOrthogonality.{u, u, uV}
    supercuspidalCoefficientEllipticOrbital.{u, v, uW}
    supercuspidalCoefficientEllipticOrbital.{u, u, uV}

end Langlands.BaseChange
