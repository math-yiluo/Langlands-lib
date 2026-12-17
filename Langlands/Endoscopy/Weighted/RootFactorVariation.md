# Variation on a fixed torus

This is a local calculation for the explicit product of
[restricted root factors](RootFactor.md). It uses the correction of
Waldspurger, *Errata* (3 November 2009), §2 and the scalar exponential
domain of *L'endoscopie tordue n'est pas si tordue*, Appendix B, p. 77.
The decomposition below is derived by expanding the four arguments in
Mœglin–Waldspurger, vol. 1, I.2.2, pp. 32–33, with that correction.

Work in a complete ultrametric normed field $E$ of characteristic zero with
$\lVert p\rVert<1$ for a prime $p>2$. Fix $\zeta$ of finite order prime to
$p$ and write $\nu=\zeta\exp(x)$ with $x$ in `rootExpDisk p E`. For a
character trivial on principal units, define
$$
 D(\zeta,x)=\begin{cases}x&\zeta=1,\\ \zeta-1&\zeta\ne1.\end{cases}
$$
The character takes the same value on $\nu-1$ as on $D(\zeta,x)$, and the
same value on $\nu+1$ as on $-D(-\zeta,x)$. Here characters are extended
by zero. In particular when $\zeta=1$ the corrected doubled factor is one,
including when $\chi(2)$ is nontrivial.

For the first identity, if $\zeta=1$, factor off the principal unit
`rootExpSlope x` from the [exponential estimate](RootExponential.md).
Otherwise $\lVert\zeta-1\rVert=1$. Indeed, if $\zeta$ were congruent to
one, the geometric sum of length its order would be congruent to this
order, a unit, while the sum vanishes. The perturbation
$\zeta(\exp(x)-1)$ then has smaller norm than $\zeta-1$. For the second
identity apply the first to $-\zeta$, still of order prime to $p$.

`RootFactor.leading` makes both substitutions, factoring $\nu^2-1$ in
the squared case. At most one of the two differences vanishes at $x=0$.
For any denominator $b\in E^\times$ the resulting character value is its
value at $b$ times $\chi(x/b)$ if a vanishing difference occurs, or just
its value at $b$ otherwise. `correctedDeltaII_factor` multiplies these
identities over a finite family with possibly different fields. The factor
`rootConstant` is nonzero. It equals one when the characters are trivial
on units and the $a$-data and denominators are units, since every argument
at $b$ then has norm one.

The constant is independent of the linear variables for fixed torus and
root data. Its variation with the torus, the identification of the active
orbits and denominators with the descended Lie data, and the implicit
pairing in the transfer factor require separate arguments.
