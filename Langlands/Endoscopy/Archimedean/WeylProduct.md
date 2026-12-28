# Projective multiplication of the ordinary self-intertwiners

Waldspurger, *La formule des traces locale tordue*, §1.11, p. 24,
constructs a representation $r_P$ of the lifted ordinary stabilizer.
The subgroup $W^G_0(\sigma)$ used in the definition of the R-group is
the image of its kernel in $W^G(\sigma)$. The quotient by this subgroup
also occurs in the twisted construction in §2.8, p. 41, underlying the
elliptic parameters of Mœglin–Waldspurger IV.1.2, p. 429.

`Induction.WeylProductStatement` expresses the multiplication law at the
level of circles of unitary operators. Assume `DiscreteParabolicChangeStatement`,
`IsConnectedRealPoints` and `IsInnerType`. Take a parabolic pair $P$ with
Levi $M$, a unitary irreducible discrete series $\sigma$ of $M$, and its
imaginary split exponent $\nu$ as in `DiscreteData`. Write $C(g)$ for the
operators satisfying `IsWeylOperator` at $gM$. These are constructed by
transport of the inducing data, a specializing change of parabolic and
translation by $g^{-1}$.

The identity belongs to $C(1)$. For $Z\in C(g)$, the inverse belongs to
$C(g^{-1})$. For every $T\in C(h)$ one has $ZT\in C(gh)$, with $T$
applied first. The formula quantifies over group representatives, so
it does not require a group structure on the ambient coset space $G/M$.

`Induction.weylKernel` consists of the cosets whose operator circle
contains the identity. For $Z,T$ as above, $g^{-1}hM$ belongs to this
kernel exactly when $T=aZ$ for some $a$ of modulus one. In the source
construction the central circle acts by scalars, so a scalar representative
can be multiplied by an inverse phase to act as the identity. This explains
the projective formulation of the kernel. The statement makes no choice
of a multiplicative normalization of the specializing return operators.
