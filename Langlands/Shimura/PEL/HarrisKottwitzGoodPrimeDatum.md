# The Harris PEL datum from an integral chart

The local hypotheses in §5 of Kottwitz's *On the λ-adic representations
associated to some simple Shimura varieties* (Invent. Math. 108, 1992,
pp. 653–665) are bundled in `HarrisKottwitzPrimeLocalDatum`.
`harrisOrderPrimeLocalDatum` constructs this datum from an integral
matrix chart at an unramified prime, equality of integral coordinates
for the order basis and its trace dual, and a polynomial over the
\(T\)-integers lifting the reflex determinant. The prime is assumed
to lie outside the rational primes below \(T\).

The datum uses the localized Harris order and the lattice spanned by its
basis over \(\mathbf Z_p\). The chart carries the lattice to the product
matrix order, which gives closure under multiplication. For maximality,
the chart transports a finite algebra containing the localized order to
a finite algebra containing the product matrix order, so maximality follows
from `integralMatrixOrder_maximal`. Equality of the integral basis and
trace-dual lattices gives self-duality. Finally `integerToPrimeLocal` maps
the determinant polynomial into the localized reflex coefficient ring.
The images of the basis vectors in the rational algebra agree with those
of the global integral basis, so the determinant uses the basis in the datum.
