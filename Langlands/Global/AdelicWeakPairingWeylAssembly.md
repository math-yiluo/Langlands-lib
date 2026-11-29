# Assembly of the regularized Weyl pairing from the equal-Levi terms

`EqualLeviEisensteinInducingPartStatement` describes the square-integrable
inducing part of a weak Eisenstein constant term from a proper standard
parabolic on a dense open set of imaginary parameters. The statement assumes
a positive matrix dimension and a maximal Iwasawa compact with maximal
intersections in all standard Levis and the specified positive-torus
compatibility. It supplies a finite family of fixed inducing vectors
with holomorphic scalar coefficients and the associated Weyl conjugations
and Levi retractions. The unique identity label at the inducing parabolic
uses the original vector with coefficient one. The difference between the
weak Eisenstein term and the sum of these twisted vectors is orthogonal to
the square-integrable inducing forms on every positive slice. The equal-Levi
terms in Delorme's (4.3) supply the vectors, and (4.6) is used for the
remaining terms induced from proper parabolics of the target Levi. The
assembly takes this description as an input.

`regularizedWeakPairingWeylAssembly` proves
`RegularizedWeakPairingWeylAssemblyStatement`. The consequent,
`RegularizedWeakPairingWeylPresentationStatement`, assumes
`WeakConstantTermComponentPairingIntegrableStatement` independently of the
equal-Levi input and uses the regularized pairing at central translate one.
The generic weak pairing expansion supplies the weak terms of the tested form
at one parameter, and their unitary components can be fixed independently of
the parameter. `weakConstantTermUnitaryComponents` applies the component
integrability hypothesis to each square-integrable inducing vector and each
unitary tested component. These absolute convergence witnesses on all
positive slices are needed before constructing the polynomials. For each
inducing vector and tested component, choose one normalized coroot
polynomial valid for every twist. The Weyl transport is invertible, so each
coroot denominator has a nonvanishing witness on the imaginary axis. Remove
the finite union of their zero sets and intersect with the two supplied
generic sets. This leaves a dense set on which the fixed-polynomial cone
comparison applies at every parabolic. Summing with the supplied volume
factors gives the Weyl expression for the holomorphic representative on
the ray, whose truncation parameters are eventually regular. The weights
are holomorphic where both the original representative and the intertwining
coefficients are holomorphic.

A retained label is indexed by the unique identity inducing vector and
one unitary component at the inducing parabolic. Its constant weight is the
supplied volume factor of that parabolic. The polynomial used in its cone
term, evaluated at twist zero in the component pairing, gives the untwisted
normalized slice term in relative coroot coordinates with the negative
exponent of the tested component. Reindexing the retained labels by these
components and summing gives the normalized weak pairing. Absolute
convergence follows by finite summation of the same component integrability
witnesses. This produces
`HasNormalizedWeylRayPairing` with the same symbols in both formulas.

The source is Patrick Delorme, *On the spectral theorem of Langlands*,
Advances in Mathematics 426 (2023), 109107, (4.3), pp. 16–17, (4.6),
pp. 17–18, (7.9)–(7.12), p. 25, Proposition 7.8, p. 33, and Lemma 7.11,
p. 35. The PDF in `delorme-2023-spectral-theorem-langlands` has SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
