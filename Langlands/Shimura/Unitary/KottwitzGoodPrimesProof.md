# Almost every prime is a Kottwitz good prime for a compact open level

`kottwitzGoodPrimesCofinite` proves `KottwitzGoodPrimesCofiniteStatement`.
It gives a finite set of exceptional rational primes for each compact
open level of the finite adelic similitude group. At every remaining
prime the CM field is unramified, a standard antidiagonal chart exists,
and the level is a product under the prime-to-prime splitting, with the
local component given by the integral points of that chart. This
establishes existence of the finite set used in conditions (a) and (b)
of R. E. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. **108** (1992), pp. 655–656.

Choose a \(K\)-basis of the algebra and use the integral basis of \(K\)
over \(\mathbb Q\) to form a rational tower basis. Outside a finite set of
places of \(K\), the completed algebra is split and has a matrix chart
carrying the completed \(K\)-basis lattice onto the integral matrix
order. The regular-trace dual basis and the multiplication table supply
the integral order comparison. The proof also requires integrality of
the involution coefficients and \(2^{-1}\). Contracting the finite sets
of exceptional places gives a single finite set of rational places.
The finite ramification set of \(K/\mathbb Q\) is excluded as well.

For each remaining rational place the chart construction uses an integral
Hermitian basis change at each fixed place and transports one chart to
the other in each two-place conjugation orbit. The resulting charts
preserve the integral matrix orders and put the involution into the
antidiagonal form. The integral comparison for the completed tensor
decomposition identifies the product of those orders with the lattice
of the rational tower basis.

Compactness of the given level yields a uniform finite exceptional set
for the integrality of the local images and their inverses. Openness
includes the entire chart level supported at any remaining single place.
For this inclusion, the local multiplier and its inverse are integral
by the similitude equation and the nonzero identity coordinate, whose
inverse is integral at almost every rational place. Multiplying by
elements supported at that place then gives the product with the
away-from-prime projection. The equivalence between rational finite
places and rational primes gives the required `Finset ℕ`.
