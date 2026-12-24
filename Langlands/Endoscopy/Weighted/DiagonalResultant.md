# Reduced discriminant in endoscopic generator coordinates

Let $E$ be a root induction with endoscopic root set $S$ in the ambient set
$I$. The inclusion of $S$ gives a root subdatum on the original lattices.
When the ambient Weyl order is a unit in $k$, `exists_resultant` applies
`TameResultant.exists_of_unit` to obtain an invariant half-product of the
complementary roots. Fix such a half-product with indexing set $U$ and a
system of homogeneous polynomial generators $T$ for the endoscopic invariants.

Write $d,r$ for `endoscopicDiscriminant` and `resultantPolynomial` in these
coordinates. They are weighted homogeneous of weights $|S|,|U|$ respectively,
since after pullback to toral coordinates they are products of that many
linear forms. The polynomial $\Delta=dr$ defined by `reducedDiscriminant`
is squarefree by transport across the generator isomorphism, and has weight
$|S|+|U|$.

The endoscopic chart acts on the character lattice by the identity, so the
factorization in `TameResultant` gives the ambient polynomial
$F=(-1)^{|U|}dr^2$. Thus $\Delta$ divides $F$, and
$\Delta^2=(-1)^{|U|}Fd$. The latter identity implies $F\ne 0$ and the
former bounds the total degree of $\Delta$ by that of $F$, hence by $|I|$
using `LeviQuotientChart.totalDegree_ambientDiscriminant`. On evaluating
in any integral domain over $k$, $F$ and $\Delta$ are nonzero at exactly
the same points.

The action induced by $E$ fixes both $F$ and $d$. It therefore fixes
$\Delta^2$. Equality of squares in the polynomial ring gives invariance
of $\Delta$ up to sign for every group element.
