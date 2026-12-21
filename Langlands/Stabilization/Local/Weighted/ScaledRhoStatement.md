# Locality and ray sums for scaled coefficients

`ScaledRhoLaws` states the finite root calculation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.8(5)–(8), pp. 206–208. The Euclidean space models the
real character space of the splitting torus. The Levi flat $a$ models
the connected centre, and $b\subseteq a$ models its split component.
Let $T,U$ denote the nonzero scaled and ordinary restrictions to $a$.

## Passing to the group for a root

Fix $\alpha\in b$. Select the absolute roots whose scaled images on $b$
belong to $\mathbb Z\alpha$. The nonzero scaled restrictions to $a$
of this selection form exactly the subset $T'$ of $T$ cut out by the
same condition. For each $\beta\in T'$ the absolute roots defining
$G_\beta$ are unchanged under selection, by transitivity of integer
multiplication. Hence one can use the same leading vectors for all such
$\beta$. For any two leading functions agreeing there, the recursive
coefficients agree on $T'$ and the projected sums agree at $\alpha$.
This is the coefficient part of (7). The construction of the rational
form of $G_\alpha$ is separate from this finite calculation.

## Comparing the ordinary and scaled systems

For $\beta$ indivisible in $T$, its positive rational ray in $T$ consists
precisely of its positive integral multiples that occur. Moreover, all
the ordinary roots on that ray occur already in $G_\beta$. Indeed, the
scaled restriction of each of their absolute lifts is on that same ray,
so it passes the integral selection test by the interval property (4).

Let $\tau$ be the ordinary coefficient function on $a$. As in the
reduction to a maximal Levi on pp. 207–208, assume that in each such
$G_\beta$ the ordinary coefficients calculated by `SplitRhoModel.ordinary`
agree on this ray with $\tau$. This locality hypothesis concerns only
the ordinary coefficients. The sum of `scaledRhoSplit` on the ray is
then the sum of $\tau$ on the corresponding ordinary ray, by the defining
subtraction (6). The statement gives the equality for every representative
in $T\cup U$.

The same equality holds for `scaledRho` and `projectedRho b U τ` on
nonzero rays after projection. Several rays upstairs may contribute to one
ray downstairs. Regrouping the projected sum over those rays gives (8)
without a choice of indivisible representatives on $b$. This form also
applies to a subspace $b$ for which only the rational ray partition is used.
