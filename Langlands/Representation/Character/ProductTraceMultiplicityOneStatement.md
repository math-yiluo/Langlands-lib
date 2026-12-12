# Multiplicity one from an identity of product characters

`Langlands.Character.ProductTraceMultiplicityOneStatement` states a criterion
for recognizing a single term in a convergent spectral sum. It is an internal
extension of the separation problem in `CharacterSeparationStatement` to
products and families with repetitions.

Fix finitely many Hausdorff locally compact totally disconnected groups
`G v`, with Borel measurable structure and Haar measures `μ v`. For each
index `i` and each `v` let `π i v` and `σ v` be irreducible admissible
complex representations. The carrier spaces can vary within a common
universe. Suppose for all tuples of Schwartz–Bruhat functions that

\[
 \sum_i\prod_v\Theta_{\pi_{i,v},\mu_v}(f_v)
   = \prod_v\Theta_{\sigma_v,\mu_v}(f_v),
\]

with convergence of the net of sums over finite subsets. Then the index
type has exactly one element `i`, and `π i v` is equivalent to `σ v` for
every `v`. This includes the empty product. The coefficients in the sum
are all one, and repetitions count separately.

The criterion is motivated by trace comparisons such as
`KPCuspidalLiftedTraceIdentityStatement`. On normalized compact open
subgroup idempotents the characters are dimensions, so convergence detects
only finitely many nonzero terms at each fixed level. Separation on the
finite-dimensional fixed spaces then gives a way to isolate the individual
local factors. This module gives the statement only.
