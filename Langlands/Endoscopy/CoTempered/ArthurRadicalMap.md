# Weyl quotients in common radical coordinates

`ArthurRadicalMapStatement` supplies the quotient map and measure comparison
used in the regular operator comparisons for the reduction of AGIKMS §6.2.
It is an internal consequence of the left quotient model of a Weyl integral.

Let $j:H\to G$ be a continuous homomorphism taking the radical $N_E$ into
$N_D$. For Weyl lifts $v,w$ in the two groups assume
$w^{-1}=p j(v^{-1})$ on representatives with $p$ in the parabolic $D$.
Then $[n]\mapsto [j(n)]$ gives a unique continuous map between the Weyl
integration domains with the stated representative formula. The domains
are left coset spaces by the intersections with the respective conjugate
radicals. No normality of those intersections is required.

`ArthurSection.CommonMeasure` requires the two measures in the pullback
coordinates to be Borel measures given by the same measured parameter space.
A point gives a radical representative $y$ on the smaller side and $j(y)$
on the larger side, sent back to the two pullback quotients by the inverse
Weyl charts. Only measurability of the smaller coordinate map is required
in addition to the two pushforward identities. With these inputs the
induced map in pullback coordinates preserves the measures. This addresses
the measure field of `MatchesWeyl`. The overlap of the convergence regions
and the comparison of normalizing factors are separate conditions.
