# Outer descent for a moving orbital integral

`OuterFiberStatement` gives a conditional reduction of the outer integral
in Arthur, *The local behaviour of weighted orbital integrals*, §6,
pp. 250–252. The general position filter comes from the deformation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–196. This module states the reduction without proof.

Write $Z\le H\le G$ for the stabilizer and intermediate subgroup, and
identify $H$ with $D$ and $Z$ with $A\le D$ using `OuterMeasures`.
Let $P_b$ denote the integrand on $Z\backslash G$ of a moving orbit $P$,
with external scalar $\delta(b)$. `MovingOrbit.Outer` requires a fixed
compact open level $K$ and compact set $T\subset H\backslash G$.
For $b$ sufficiently near one in general position, $P_b$ must be strongly
measurable, right $K$ invariant, and supported over $T$.

For each $g$ with $Hg\in T$, require that

$$
Ax\longmapsto P_b(Zj(x)g)
$$

agree eventually with a finite complex linear combination of
`parabolicTerms`. Each summand is the integrand of a moving orbit on a
twisted space for $D$, with `MovingOrbit.Parabolic` data for the inner
quotient measure, eventually integrable there, and with external scalar
eventually equal to $\delta(b)$. Both the coefficients and the summands
can depend on $g$. The coefficients are independent of $b$.

`OuterQuotientStatement` supplies finitely many representatives, so a
single eventual assertion suffices for their expansions. By linearity
and `ParabolicFiberStatement`, the fiber integrals multiplied by
$\delta(b)$ agree generically with elements of the complex span of
`correctedTerms`. The criterion for integrability in `OuterQuotientStatement`
then gives eventual integrability on $Z\backslash G$. Its integral formula
multiplies the fiber integrals by the fixed volumes of $HgK$ and adds them.
This gives the asserted generic equality for `P.integral`.
