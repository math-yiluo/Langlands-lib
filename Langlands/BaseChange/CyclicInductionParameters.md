# Coefficient parameters for regular cyclic induction

Herb, *Matching theorems for twisted orbital integrals* (1995), uses local
descent and compact patching in Lemmas 2.5–2.6, printed pp. 415–417, and
Theorem 3.10, printed pp. 427–428. The following consequences of restriction
of scalars supply the parameter comparisons in that argument for general
linear groups.

`restrictionCoefficients` applies the matrix restriction map to the
action of the indeterminate in the monic polynomial quotient of the
input coefficient tuple. The characteristic polynomial of this
companion matrix is the input polynomial. The
[Galois product formula](CyclicInductionCharpoly.md) identifies the
restricted polynomial with that of any matrix having the input
polynomial. This gives a continuous coefficient map on the full tuple
space. When a restricted tuple represents a regular member of the base
group, its companion matrix over the extension has nonzero determinant
by the determinant-norm identity. The resulting extension group element
is regular after restriction.

The spectral norm of the finite extension gives its supplied module
topology. Over this field the Gauss norm is multiplicative, and a monic
polynomial has Gauss norm at least one. The input polynomial is a monic
factor of the restricted polynomial after extending scalars. A compact
set of restricted tuples bounds the Gauss norm of the restricted monic
polynomials and therefore bounds every input coefficient. The inverse
image is closed by continuity. In the finite product of the locally
compact normed field, closed bounded subsets are compact.

An ordinary regular orbit chart meeting a regular restricted class gives
a continuous section with values in the extension group up to one fixed
conjugation. The chart representatives all belong to the same
centralizer. Conjugate the representative at the chosen parameter to
the restricted element. The other conjugated representatives then
belong to its centralizer and lift continuously along the
[common centralizer isomorphism](CyclicInductionRestriction.md).
