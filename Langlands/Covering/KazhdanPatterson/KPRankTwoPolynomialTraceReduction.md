# From continuous lines to the polynomial comparison

`kpRankTwoPolynomialTrace_of_selberg` proves
`KPRankTwoPolynomialTraceReductionStatement`. It deduces
`KPRankTwoPolynomialTraceStatement` assuming the ordinary unramified
identification `KPRankTwoOrdinaryParametersStatement` and the trace identity
`KPRankTwoSelbergComparisonStatement`. This is an internal reduction.
The two hypotheses include the local genericity consequence and the analytic
trace construction, respectively. Neither is proved here.

## Spherical variables

For each character of the two marked elements, let $s,p$ be their values,
and let $s_0,p_0$ be the values at the distinguished term. Use

$$
 x = \bigl(|s-s_0|^2+|p-p_0|^2\bigr)/M.
$$

Here $M$ is the positive bound from the comparison at that place. This
puts every coordinate in $[0,1]$ and sets the distinguished value to zero.
Zero forces equality of sums and products and thus of the polynomials
$1-sX+pX^2$. For the auxiliary terms this gives the required implication
at the places where the isobaric system supplies the Euler polynomial.

`KPRankTwoSelbergComparison.polynomial` keeps the discrete and auxiliary
indices, the nonzero detecting coefficient, and all test-dependent signed
coefficients of the comparison. For each polynomial insertion in a finite
set of outside places it takes `kpHeckeDistanceTest` in the corresponding
algebra. Compatibility of the marked elements with star evaluates these
insertions as the desired products of real polynomial values. The further
free test at the distinguished outside place remains available even if it
already carries an insertion. Apply `kpHeckeDistance_bound` to that test,
using summability of the discrete terms and the given continuous lines.
The resulting majorant comes from the absolute densities on the lines.
It has no atoms because each coordinate is a quadratic in a cosine with
nonzero leading coefficient and nonzero frequency.

## Local components

Choose a spectral system attached to the cuspidal realization by
`cuspidalSpectralAttachmentExistence`. Enlarge the initial set of the
analytic comparison by the exceptional set of that system and the finite
set where the ordinary identification may fail. At the places of the
supplied finite set, `kpDiscreteFiniteComponent` gives admissible
irreducible isotypic models of all the discrete subspaces. The comparison
applies to this choice.

Outside this set, equality of coordinates gives equality of the polynomial
of the two power parameters with the ordinary Euler polynomial. The ordinary
identification now gives a nonexceptional ratio and realizes the ordinary
component. The linear principal series is irreducible by
`rankTwoLinearPrincipal_irreducible`. On the cover, remove the determinant
twist of exponent zero in the cocycle criterion and apply
`KPPrincipalSeriesCharacter.rankTwo_irreducible` with the local defect law.
The embedding of the irreducible local model into this principal series is
bijective by irreducibility. Precomposing the isotypic family with the
inverse equivalence gives the required isotypic property for the whole
principal series. This proves `KPOutsidePrincipalPair` at each coincidence.
