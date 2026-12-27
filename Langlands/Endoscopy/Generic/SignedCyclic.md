# A common power basis on the cyclic locus

Fix a finite extension $E/F$ of characteristic zero, an involutive
$F$-automorphism of $E$ (possibly the identity), and its signed adjoint $S$
on matrices of size $n+1$. Let $Z$ be the lower unit shift.

Suppose the $u_j Z^{k_j}$, with $u_j\in E$ and $0\le k_j\le n$, form an
$F$-basis of the space of $S$-skew matrices commuting with $Z$.
`SignedCyclicStatement` says that the $u_j X^{k_j}$ form an $F$-basis of
the corresponding space for every skew $X$ admitting a vector $t$ with
$t,Xt,\ldots,X^nt$ linearly independent over $E$.

This linear algebra consequence of cyclicity supplies a criterion for the
power frame in the signed slice calculation. Polynomial evaluation in
degrees through $n$ identifies the two centralizers as vector spaces and
intertwines the signed adjoints. The cyclic vector is a hypothesis, and
the matrix need not be nilpotent or semisimple.
