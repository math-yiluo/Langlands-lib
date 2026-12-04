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

The compactness theorem `isCompact_preimage_restrictionCoefficients`
assumes that `F` is a nonarchimedean local field and that `E` is a
finite cyclic extension of `F`, with Galois generator `σ` of order `d`
and with its topology as a finite-dimensional `F`-module. Under these
hypotheses the ultrametric spectral norm of `E` over `F` gives the
supplied module topology. For the radius-one Gauss norm built from this
ultrametric norm, the Gauss norm of a product is the product of the
Gauss norms, and a monic polynomial has Gauss norm at least one. (Over
an archimedean field such as `ℂ` multiplicativity fails, for instance
for `(X + 1)^2`.) The cyclic product formula makes the input polynomial
a monic factor of the restricted polynomial after extending scalars. A compact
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
