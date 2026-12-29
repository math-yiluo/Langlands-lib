# Adjoint coordinates and changes of form

This module derives linear algebra used in the change of Weil index from the
weight decomposition in `RootWeil`. It extends skew invariance of the bilinear
form from the original Lie algebra to the scalar extension by trilinearity
and the bracket formula on pure tensors.

For a rational vector acting diagonally with eigenvalues $d_i$, the projections
intertwine its adjoint action with multiplication by $d_i$. This is checked
one summand at a time, then extended by induction over the direct sum. Thus,
when $d_0=0$ and every root value is nonzero, the centralizer is cut out by
vanishing of the root projections. Applying Galois automorphisms and testing
on a nonzero root coordinate gives equivariance of the eigenvalues. Together
with the negation identity this produces an $a$-datum, taking value one off
the roots.

If $[x,\tau v]=[\tau x,v]$, project this equality to each root line. Dividing
by $d_i$ shows that $\tau$ acts in these coordinates by $d'_i/d_i$, where
$d'_i$ comes from $\tau x$. Surjectivity of $\tau$ and existence of a nonzero
coordinate force $d'_i$ to be nonzero too.
