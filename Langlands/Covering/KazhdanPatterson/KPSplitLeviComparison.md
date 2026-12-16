# Split Levi terms in the corrected word comparison

`KPTraceCoverData.SplitLeviTerm` collects one pair of rational Levi class
sums, their coefficients and their orbital functions. The two coefficients
are supported on primary blocks and agree across the power map there.
The covering weight has inverse coefficient covariance and Levi invariance.
The ordinary side has compact adelic support at the level of characteristic
polynomials of powers. The two orbital functions admit a common finite
splitting as in `HasSplitMatch` wherever the ordinary coefficient is nonzero.

## Comparison on the coefficient support

`coeff_translate` proves invariance of the ordinary coefficient on the
whole block scalar orbit. For primary elements the two coefficient identities
have the same right hand side because the powers agree. For a nonprimary
element, a translate with nonzero coefficient would be primary, so translating
back would give a contradiction.

Replace the linear orbital function by zero off the coefficient support.
This leaves the weighted class sum unchanged, and the modified function is
invariant under simultaneous translation by a root of unity. On a supported
orbit the diagonal invariance and the relative sum both follow from the local
products in `HasSplitMatch`. Thus `leviGeometricComparison` gives summability
of both class sums and equality of the linear sum to $n$ times the covering
sum. The factor $n$ comes from summing over the diagonal roots.

## Word traces

`KPGenuineBlockIdentity.of_splitLevi` assumes two trace formulas including
fixed families of corrections, genuine Levi traces and ordinary contributions
with block word expansions. For each word they give finite geometric sums
with the same Levi terms and weights, with an extra multiplier $a n$ on the
covering side. The class sum comparison implies that the corrected covering
trace is $a$ times the corrected ordinary trace. `KPGenuineBlockIdentity.of_levi`
then gives a block expansion for the scaled ordinary trace minus the genuine
trace. The geometric sums can vary with the word. Constructing the two trace
formulas with those normalizations and correction families is an additional
analytic problem.
