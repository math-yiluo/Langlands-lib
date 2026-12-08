# Reduction to the signature-matrix representation

`HarrisMatrixDiscreteSeriesLowestKTypeStatement` expresses the lowest compact
type and positive-root weight bound in the signature-matrix model of the
multiplier-one group. It uses a continuous irreducible admissible Hilbert
representation, the discrete-series condition for a Haar measure, and a
nonzero finite-dimensional Lie module with the same infinitesimal character.
The grading, highest weight line and root sum have the same normalizations as
in `HarrisDiscreteSeriesLowestKTypeStatement`.

`harrisDiscreteSeriesLowestKType_of_matrix` realizes a packet summand as a
matrix representation. Square-integrability passes to the matrix group by
pullback to the open multiplier-one subgroup and change of variables under the
group chart. The compact-finite Lie equivalence intertwines the enveloping
algebra actions, so the scalar action of the centre agrees with that on the
restricted dual coefficient module. The equivalence identifies the compact
highest weight spaces by transporting the annihilation and diagonal eigenvalue
conditions. It preserves their dimensions and sends nonzero vectors to
nonzero vectors, giving the two conclusions of the Harris statement.

The multiplicity and weight-bound formulas originate in Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition, Chapter II, Proposition 5.2. The reduction uses the
signature chart and compact-finite comparison in `HarrisPacketSummandMatrix`.
