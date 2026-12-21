# Nonstandard transfer on Lie algebras

The source is Waldspurger, *L’endoscopie tordue n’est pas si tordue*, manuscript of 15 May 2006 (`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256 `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`). The field convention is on p. 7, the ordinary quotient integral and stable sum in §§1.5–1.6 on p. 12, the nonstandard transfer equality and conjecture at the end of §1.7 on pp. 14–15, and the measure convention in §3.10 on p. 39. Section 1.8 concerns a subsequent theorem. The type 3 correction in §2 of the 2009 errata (`waldspurger-2009-errata-pondere-tordu`, SHA-256 `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`) concerns twisted factors. No such factor appears in the nonstandard equality.

Let $F$ be a nonarchimedean local field of characteristic zero and $K$ an algebraic closure. Fix a [nonstandard triple](Triple.md) and Haar measures $dg_i$ on $G_i(F)$ (`AmbientHaar`). `LieTest` consists of locally constant compactly supported complex functions on the rational Lie algebra, with its $F$-module topology. The groups use the rational point topology and the measures use the Borel structures.

## Centralizer measures

Let $X$ be a regular geometric toral parameter and write $X'=jX$ for its image under `LeviTriple.lieMap`. Let $Y$ and $Z$ be rational representatives of the [corresponding classes](TripleClasses.md). Put $T_Y=G_{1,Y}$ and $\mathfrak t_Y(F)=\ker(\operatorname{ad}Y)$, and likewise for $Z$. `AtTorus` expresses $\operatorname{Ad}(g)Y_K=X$ using the pinned torus tangent vector `Weighted.DiagramLieCoverTorus.vec`. Choose $g,h$ carrying $Y_K,Z_K$ to $X,X'$. `LeviTriple.IdentifiesCentralizers` requires an $F$-linear isomorphism $e:\mathfrak t_Y(F)\to\mathfrak t_Z(F)$ acting by
$$
 \operatorname{Ad}(h)(eV)_K=j\big(\operatorname{Ad}(g)V_K\big)
$$
for every $V\in\mathfrak t_Y(F)$. The same two conjugators must work for the base points and all directions. In particular this condition constrains the map on the entire centralizer Lie algebra.

`LeviTriple.MatchedMeasures` requires $e_*dV_Y=dV_Z$ for such an identification for **each** pair of rational representatives in the two finite families. Thus the scales are linked across both families. For each representative `ExponentialMeasures` requires a neighborhood of zero on which the exponential into the stabilizer exists uniquely and, for every open neighborhood $W$ of zero contained in it,
$$
 dt_Y(\exp W)=dV_Y(W).
$$
`Weighted.IsLieExponential` uses the matrix exponential series in every algebraic representation. Here only a neighborhood of zero is used. This implements both steps of §3.10, including any change of Lie volume caused by $j$. There is no extra determinant multiplier in the orbital integral.

## Integrals and matching

The stabilizer is taken for `Weighted.RationalLie.rationalAdjoint` on rational Lie elements. `OrbitMeasures` contains additive and group Haar measures as above, and a quotient measure $dq_Y$ satisfying `QuotientIntegration.IsCompatible`. In particular, for every compactly supported continuous $u$ on $G_1(F)$,
$$
 \int_{T_Y(F)\backslash G_1(F)} \int_{T_Y(F)} u(tg)\,dt_Y\,dq_Y(g)
 =\int_{G_1(F)} u(g)\,dg_1.
$$
For `StableFamily` the finite family $Y_a$ meets every rational orbit in the stable class exactly once, as expressed by `Weighted.LieOrbitRepresentatives`. Its `sum` uses `ActionOrbital.orbitalIntegral` to form
$$
 SO_Y(f_1)=\sum_a\int_{T_{Y_a}(F)\backslash G_1(F)}
 f_1(\operatorname{Ad}(g^{-1})Y_a)\,dq_{Y_a}(g).
$$
There is no discriminant or averaging over the number of rational classes. The other side has its own representatives and quotient measures.

`LeviTriple.Matches` states $SO_Y(f_1)=SO_Z(f_2)$ at every corresponding regular semisimple pair. It ranges over regular $X$ for which both rational loci are nonempty. It explicitly requires the existence of matched families there and, for every such choice, integrability of every summand on both sides and equality of the sums. These clauses express the existence of the integrals implicit in the source formula.

`Triple.Transfer` asks for a match for each $f_1$ and a match for each $f_2$, with the ambient measures fixed. Section 1.7 states the direction starting from $f_2$. Interchanging the groups and taking the inverse comparison gives the opposite direction, with the centralizer measures transported by the inverse isomorphism. `TripleTransferStatement` quantifies this conjecture over the fields, triples and ambient measures above.
