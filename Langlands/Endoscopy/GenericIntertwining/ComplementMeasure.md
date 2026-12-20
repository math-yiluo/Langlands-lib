# Invariance of a quotient measure obtained from a complement

For the integral in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
§1.7, pp. 23–24, one may use a complementary subgroup for the quotient
of a radical. This module proves a general criterion for doing so in the
measure calculation of §2.3, p. 41. The result leaves the scale of the
Haar measure free. The choice of scale in §1.2, p. 17, enters separately.

Let \(H,U\) be closed subgroups of a second countable locally compact
Hausdorff group \(G\), with \(G=HU\) and \(H\cap U=\{1\}\).
`ClosedComplement.quotient` identifies \(U\) with \(H\backslash G\).
Disjointness and factorization give a bijection. The open mapping
theorem for the transitive action gives continuity of its inverse.
Reading the \(U\)-coordinate in the quotient then gives the continuous
inverse to multiplication in `ClosedComplement.product`.

Suppose every compact subset of \(G\) lies in a compact subgroup. For
any Haar measure on \(U\), `ClosedComplement.right_invariant` proves
that its image on the quotient is invariant under right translation by
every element of \(G\). Indeed the compact containment condition descends
to closed subgroups, so the Haar measures on all three groups are
two-sided. Apply the existence of a compatible Weil quotient measure
and compare its pullback to \(U\) with the given Haar measure by
uniqueness. The quotient measure is nonzero, so the scalar relating the
two may be cancelled. Neither subgroup needs to be normal.
