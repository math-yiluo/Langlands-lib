# The regular maximal operator in the comparison

AGIKMS v3 states Theorem 6.5.1 on p. 114. Step 3 (pp. 115–116) compares
the maximal and refined operators. Step 4 (pp. 116–117) uses the regular
maximal value to specialize the diagram. `Rectangle.regularComparison`
uses the maximal continuation in the comparison, and `Columns.regularImages`
takes the maximal operator \(T(0)\) from `RegularIntegral` without evaluating
the uncancelled maximal fraction there.

For opposite radicals the quotient map from the target radical is a
homeomorphism. In these coordinates the compact orbit pulls back to the
set of radical elements conjugated into the compact subgroup by the
inverse lift. `StandardIntegral.opposite_measure` uses right invariance
and the mass of this set to identify the quotient measure with the
pushforward of the given Haar measure. Uniqueness of weak integrals for
smooth inducing modules then identifies the raw Weyl maps.
`RegularIntegral.agrees` applies the multiplier on the convergence set.

For the classical flags, the support of the frame and the two triangular
orders give disjointness of the maximal radical from its conjugate.
The inclusion into the refined radical gives right invariance. The two
initial domains on the exponent line and the maximal right half-plane
have a common open neighborhood by the punctured disk criterion. On it,
the regular operator and the refined integral satisfy the two tests
needed by `rationalComparison` with the same compact mass.

This result takes the `RegularIntegral` conclusion for the maximal map
as an input. It also needs the incidence and lattice data, the two
compatible long images, the compact masses, the two line domains and
the refined scalar formula. The latter is a pointwise hypothesis for every
complex \(s\), including zero, using Lean's field division even when the
denominator vanishes. This identity does not imply regularity of the refined
operator at zero. The unitary inducing data and the products used in
specializing the full diagram remain separate inputs.
