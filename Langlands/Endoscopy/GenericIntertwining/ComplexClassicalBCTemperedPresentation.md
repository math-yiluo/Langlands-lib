# Unitary principal series presentations in complex types B and C

`bcTemperedPresentation` proves `BCTemperedPresentationStatement` for
$\mathrm{Sp}_{2n}(\mathbb C)$ and $\mathrm{SO}_{2n+1}(\mathbb C)$, including
$n=0$. It applies to any Borel measurable structure and Haar measure on the
zero group and any universe for the source Hilbert space.

`bcTemperedPresentation_of_irreducible` uses the equivariant linear isometry
from `bcTemperedEmbedding` into a normalized principal series induced from a
tuple of unitary characters of $\mathbb C^\times$. Its range is nonzero,
closed and invariant. Irreducibility of the principal series makes this
range the whole space, giving the required unitary equivalence.

The irreducibility input is `bcPrincipalSeriesIrreducible`. Its hypotheses
only require unitarity of the character tuple, so the same argument applies
to singular parameters.
