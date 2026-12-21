# Compactness of filtration quotients in different coordinates

`Langlands.Endoscopy.Tempered.GradedTransportStatement` is a geometric
consequence of `GradedCompactStatement` for the nilpotent orbital integrals
used in the setting of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. It allows one to use a convenient basis for the
form and to pass from an isometry group to an open subgroup.

Let $G,H$ be topological groups, and $F$ a field. All are in universe zero.
Take a matrix representation $\rho$ of $G$ on $F^\iota$ with $\iota$ finite
and decidable equality, and isotropic flag coordinates $C$ for $H$ on $F^N$,
with $r$ isotropic pairs. Suppose $f:G\to H$ is an open embedding of groups
and a linear equivalence $T:F^\iota\to F^N$ intertwines $\rho$ with the
representation of $H$ in $C$ pulled back along $f$. Assume that some compact
subgroup of $H$ reduces lines in $C$, that the form is nondegenerate and that
the middle block outside the $r$ pairs has no nonzero isotropic vector.

Suppose $W$ is an independent, spanning integer grading of $F^\iota$, with
$T(W_i)$ and $T(W_j)$ orthogonal for $i+j\ne0$. There is a subgroup $P$ of
$G$ with compact left quotient $P\backslash G$, whose elements are exactly
those $g$ for which $\rho(g)$ preserves every filtration subspace
$\sum_{i\ge a} W_i$ by inclusion.
