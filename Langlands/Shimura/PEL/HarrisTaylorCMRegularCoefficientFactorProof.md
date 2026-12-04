# The regular distinguished factor of the Harris coefficient

`cmHarrisRegularCoefficientFactor` proves
`CMHarrisRegularCoefficientFactorStatement`.

The statement's parameters do not include the section instances
`[IsCMField F]`, `[IsScalarTower ℚ F A]`, `[Module.Finite ℚ A]` and
`[Module.Finite K W]`, which its body does not use, so the exact theorem
omits them. The main argument, `cmHarrisRegularCoefficientFactor_of_finite`,
assumes `[Module.Finite K W]`. The exact theorem obtains it from the
absolute irreducibility hypothesis by
`AlgebraicRepresentation.finite_of_isIrreducible` (module
`IrreducibleAlgebraicFinite`), applied to the points over the algebraic
closure of `K`. That theorem needs `K ⊗_ℚ A` finite over `K`. This follows
from `A` being finite over `ℚ`, which holds because `A` is finite over the
number field `F` (`D.finite`) and the unique ring map `ℚ → A` factors
through `F`.

The main argument:

The tangent differential covaries with the real group action by the
conjugation identity on real exponential curves. The actual complex
coefficient restriction has an irreducible finite-dimensional Lie
constituent with projections that separate vectors. The regular highest
weight condition on the algebraic coefficient gives a nonzero highest
vector for the actual distinguished Lie action. Choose a projection
whose value on that vector is nonzero. Its Lie equivariance transfers
the upper root and diagonal equations to the constituent. The strictly
decreasing weight exponents are the same in these equations.
