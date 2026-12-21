# Compact denominators for the two reflection operators

`ReflectedDenominatorsStatement` concerns the analytic part of the comparison
in AGIKMS, Theorem 6.5.1, Steps 3–4 (pp. 115–117) with the operators of §A.6
(p. 151). The source of the common denominator is Waldspurger, IV.1,
pp. 277–278, via `PointIntegralBridgeStatement`.

## Setting

Let $A$ be a normalized series with compact open subgroup $K$, parabolic
$D$ and Levi $M$. The group is locally compact, Hausdorff and nonarchimedean,
and $M$ is closed. The inducing family satisfies
$\pi_s(m)=\exp(s a(m))\pi_0(m)$ for real $a(m)$. Use the representative
$w=\mathrm{ls}\,\varepsilon$ supplied to `titsLift`, with the indicated Levi
normalization, and put $Q=w^{-1}Dw$ (`w.pullback`). The same-Levi quotient
measure $\nu$ is carried by conjugation to the Weyl quotient measure $\rho$.
Both quotients have Borel measurable structures.

`PointPresentation` supplies the reductive point model, the cone bound and
the restriction of sections, tests and measures used in the bridge. The
additional `ReflectionMeasure` concerns the original group. It requires the
two radical modulus conditions, the squared modulus identity and the
quotient integration formula for regular two-sided Haar measures on the
target radical and the intersection. The identification with the quotient
written using conjugation by $1$ preserves the measure and sends the class
of each representative to its own class. These are geometric and measure
hypotheses. No continuation is included in them. The formulation allows a
full even orthogonal group with a connected point model as in the bridge.
It does not construct the structural data for any particular group.

## Normalizations and conclusion

Each of $m,m_A,\kappa$ satisfies `EntireQuotient` independently. It is a
quotient of entire functions away from the zeros of its denominator, which
is nonzero somewhere. Values at those zeros are allowed to be arbitrary.
`ArthurMultipliersStatement` gives sufficient scalar data for the graded
reflection, with a common denominator for the first two and entire third
factor.

There are a real threshold $C$ and families $R_s,B_s$ on the entire line.
On every nonempty open subset of $\Re s>C$, $R_s$ is $m(s)$ times the
convergent Weyl integral for $\rho$, and $B_s(D,Q)$ is $m_A(s)$ times the
convergent same-Levi integral for $\nu$. The specification of the family
`SameLeviFamily` concerns just this ordered pair. It imposes no cocycle
or inverse law on other entries. Put $N_s=\kappa(s)L(w)B_s(D,Q)$.

For each of $R,N$, `Series.ClearedValues` gives a single nontrivial entire
denominator for all compact input sections, compact evaluation points and
linear forms. Every flat coefficient is meromorphic on $\mathbb C$.
A single punctured neighbourhood of zero works for analyticity of all such
coefficients of both families. No comparison of the two multipliers or
choice of removable values at zero (`Series.CompactValue`) is asserted.
