# The lattice of twisted heights

The height chart in `TwistedHeight` records the logarithms of all
twist-invariant rational characters. For the almost compact recursion
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.6, p. 197, one needs the group of realized heights. The
Fourier parameter in `SpectralMeasure` uses a lattice in finite
dimensional real coordinates.

`HeightLatticeLaws` relates these descriptions for a connected reductive
group over a non-archimedean local field. There is a surjective integer
linear map from the actual valuation image to `HeightImage θ` sending
the valuation of each rational point to its twisted logarithm. The
source uses all rational characters. Restricting to the fixed ones can
decrease the rank.

The height image is a free, finitely generated abelian group. Write
$n$ for its integer rank. Then `heightLattice n`, the integer span of
the standard basis in $\mathbb R^n$, satisfies `Spectral.FullLattice`.
There is an additive identification of the realized heights with this
lattice. Under that identification every additive map from the heights
to a real vector space has a unique real-linear extension to
$\mathbb R^n$. In particular one can extend the inclusion of the
height image in the original logarithm coordinates.

This is a coordinate construction, based on the finite generation
of the rational valuation image in `RationalImageLattice`. It neither
requires a preferred basis nor identifies the space of all real
functions on the fixed characters with the real span of the heights.
