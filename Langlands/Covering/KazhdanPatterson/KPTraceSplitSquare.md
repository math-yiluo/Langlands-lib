# The signed square on the real split torus

For a list $a$ of nonzero real diagonal entries, `kpTraceSplitSign a` contributes
one factor of $-1$ for each unordered pair of negative entries. This formula
specializes `kpTraceRealRootSign` to distinct real roots. The formula on the
diagonal also makes sense for repeated entries.

`kpTraceSplitSign_torusPairing` separates the diagonal cocycle self-pairing
into this sign, viewed in the real square roots of unity, and the determinant
self-pairing raised to the parameter $c$. Indeed the real quadratic Hilbert
symbol is negative precisely when both inputs are negative. Squaring the
Bruhat lift and applying the two corrections in `realSignedSquare` therefore
gives exactly the Bruhat lift of the squared diagonal.

`realSignedSquare_split` identifies the result with the positive triangular
lift at $(2t,1)$ whenever $\exp(t_i)=|a_i|$. The diagonal $\exp(t)$ has the
same square as $a$. Its self-pairing is trivial and the squares of any two
lifts agree, since the central kernel has exponent two. Applying the
triangular multiplication law gives the stated coordinates. No continuity
of the Bruhat section is used.
