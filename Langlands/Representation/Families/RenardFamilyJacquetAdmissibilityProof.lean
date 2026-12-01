import Langlands.Representation.Families.RenardFamilyJacquetAdmissibilityReduction
import Langlands.Representation.Exponents.UniformCompressionStabilization

/-! # Renard VI.9.5: the Jacquet module of an admissible `(G, B)`-module

This module proves `JacquetAdmissibleStatement` (Renard 2026, VI.9.5): for an actual
rational parabolic `P = MN` of a connected reductive group over a nonarchimedean local
field and a reduced Noetherian finitely generated `ℂ`-algebra `B`, the normalized Jacquet
module of a smooth flat `(G(F), B)`-module with finitely generated compact-open fixed
modules has finitely generated fixed modules under every compact open subgroup of `M(F)`.

The proof applies the reduction `jacquetAdmissible_of_uniformCompressionStabilization` to
the proof `RationalPointFamily.uniformCompressionStabilization` of the uniform
stabilization Proposition of VI.9.1.
-/

namespace Langlands.Renard.AlgebraicFamily

universe u' uB' uV'

/-- Renard VI.9.5: the normalized Jacquet functor `r_P^G` sends admissible
`(G(F), B)`-modules to families whose compact-open fixed modules are finitely generated over
`B`, at arbitrary independent field, coefficient and carrier universes. -/
theorem jacquetAdmissible : JacquetAdmissibleStatement.{u', uB', uV'} :=
  jacquetAdmissible_of_uniformCompressionStabilization
    Langlands.Aubert.General.RationalPointFamily.uniformCompressionStabilization.{u', uV'}

end Langlands.Renard.AlgebraicFamily
