import Langlands.BaseChange.EllipticPseudoCoefficientOrbitalReduction
import Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceProof

/-!
# The simple local trace formula for an elliptic pseudo-coefficient

`ellipticPseudoCoefficientOrbital` proves `EllipticPseudoCoefficientOrbitalStatement`: for every
pseudo-coefficient `f` of an irreducible admissible square-integrable representation `π` of
`GL_n(F)` with central character `χ`, the `χ`-weighted central average of the orbital integrals
of `f` at a regular elliptic element `γ` equals a positive constant times the complex conjugate
of the character value `Θ_π(γ)` (Henniart–Lemaire 2011, II.4.10, Lemme 1; Kazhdan 1986,
Theorem K(b)). The proof inserts the proved `ellipticOrbitalPseudoCoefficientExistence` into
`ellipticPseudoCoefficientOrbital_of_existence`. See the paired Markdown.
-/

namespace Langlands.BaseChange

universe u uV

/-- **Simple local trace formula for an elliptic pseudo-coefficient of `GL_n`, in central-average
form** (Henniart–Lemaire 2011, II.4.10, Lemme 1; Kazhdan 1986, Theorem K(b)). -/
theorem ellipticPseudoCoefficientOrbital :
    EllipticPseudoCoefficientOrbitalStatement.{u, uV} :=
  ellipticPseudoCoefficientOrbital_of_existence ellipticOrbitalPseudoCoefficientExistence.{u, uV}

end Langlands.BaseChange
