# Tempered embedding for complex symplectic and odd special orthogonal groups

`BCTemperedEmbeddingStatement` asserts that any irreducible unitary tempered
Hilbert representation of `Sp(2n, ℂ)` or `SO(2n+1, ℂ)` embeds by an equivariant
complex-linear isometry into a normalized principal series `bcPrincipalSeries`
with unitary inducing characters. It includes rank zero, all source Hilbert
space universes, and all Borel Haar measures on the zero group used in the
temperedness condition.

This is the embedding part of `BCTemperedPresentationStatement`. It separates
the consequence of tempered induction and the description of the diagonal Levi
from the irreducibility of the unitary principal series. Irreducibility of the
target would force the closed nonzero image to be the entire target.
