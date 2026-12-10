# Polynomial reconstruction from formal coefficients

The module connects homogeneity of a multivariate polynomial to two scaling
identities for its evaluation on a formal arc. Each variable carries a weight
of zero or one in addition to its ordinary degree. A monomial of weight \(m\)
scales by \(2^m\) when variable \(i\) is scaled by \(2^{w(i)}\). Over a
characteristic-zero domain, comparing coefficients therefore recovers the
weight from the scaling eigenvalue.

If every series coefficient descends to the polynomial ring, scaling all
variables distinguishes the common total degree \(d\). Scaling just the
variables of weight one and comparing with rescaling the series parameter
identifies the weight of coefficient \(n\) as \(n\). Such a coefficient
vanishes for \(n>d\), since a monomial of total degree \(d\) has weight at most
\(d\). The sum of the coefficients through degree \(d\) is thus a homogeneous
polynomial that gives the original series when each variable of weight one is
multiplied by the formal parameter. This is the coefficient comparison used
to pass from formal conjugation to polynomial extension in Chevalley
restriction.
