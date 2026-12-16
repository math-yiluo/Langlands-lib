# Ordered inducing characters and spherical generation at Iwahori level

For a principal-series datum $P$ and a uniformizer $\varpi$,
`KPPrincipalSeriesCharacter.sectionTuple` evaluates the inducing central
character on the individual coordinates of the diagonal power section,
using `kpSectionCellCoordinate`. Its product with exponents $b_i$ is the
value of that character on the section at $(\varpi^{b_i})_i$. This is
`sectionTuple_lattice`, by multiplicativity of the section.

Assume a normalized integral splitting, the tame condition, a primitive
$n$th root of unity and the torus cocycle formula with the Hilbert pairing
or its inverse. For a canonical tame datum with nondecreasing complex norms
of these coordinates, `contains_iwahori_of_ordered` proves that every
subrepresentation of the principal series containing its spherical line
contains the entire lifted upper-Iwahori fixed subspace. Equal coordinates
and equal norms are allowed.

The proof takes the spherical vector of scalar value one at the identity
from `KPUnramifiedSphericalLine`. The inducing central character restricts
to the central character of the whole series by `KPFixedCentreTameSeries`.
It is trivial on the split compact part of the center by fixedness of the
chosen nonzero vector. This supplies the cover spherical model of
`KPSphericalModelRealization`. Following the scalar realization in
`KPTameSeriesVector`, the scalar values are semi-spherical and the power
lattice acts through the tuple character times the lattice modulus. The
lattice calculation here uses the inducing character itself. The central
lattice element gives compatibility with the scalar character, and the
uniqueness formula for spherical vectors identifies the scalar function.
The recursion from `KPSphericalCoverRecursion` and the generation result
of `KPSectionFlagSpan` now apply.
