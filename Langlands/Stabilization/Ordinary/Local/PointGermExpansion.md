# The ordinary weighted germ expansion from compact lower identities

## Formula and normalization

Arthur, *A stable trace formula III*, §3, p. 30, (3.3), uses the expansion of the invariant integral alongside the endoscopic one. `PointGermExpansionStatement` gives a sufficient local criterion for the ordinary side at a nonarchimedean place in characteristic zero. It applies in the `SourceLevi` coordinates, including the ordinary specialization with trivial twist and character. The geometric distributions and invariant test quotients use the fixed Haar measures of the source spaces. The test in the invariant identity is a quotient class, and the test in the raw identity is a compact representative.

Let $I$ denote `I.integral`, let $x$ approach the stable parameter $D.c$ in `D.near (equisingularSupport L)`, and let $U$ be the ambient germ centre. For each fixed ambient class $f$ the conclusion gives, eventually,

$$
 I(x)(f)=g(x)(f)+I(D.\mathrm{ordinary}(x))(f)
         +\sum_{i\in H} I_{L_i}^G(g_M^{L_i}(x))(f).
$$

The diagonal uses the Shalika projection on the source. The middle sum is `invariantMiddle m`, using the ordinary components of `GermPairTerm`. The top $g$ is the ambient Shalika projection of $I$ minus the entire proper sum, with the subtraction performed before projection. Its image lies in the local dual at $U.c$. On compact representatives, the raw row has the same top and the sum of the raw upper rows applied to the prescribed lower inputs, including the diagonal index. Every other supported invariant top satisfying the displayed expansion with these same terms agrees with $g$ on a single neighbourhood as a distribution germ.

## Hypotheses and scope

`OrdinaryGermCharts` makes the hypotheses on the recursion explicit.

* `PointGermChart` requires the perturbation and linear span condition `PointExpansion` and a map of stable parameters continuous at the centre, carrying the centre to the target and commuting with the Levi chart. It applies to the original row and to each upper row. The lower germ inputs are eventually in their designated centre fibres as distributions.
* The source height is constant over a neighbourhood of the parameter. For each lower row the compact height action on geometric carriers holds. Individual finite height dependence is part of `InvariantInputs`.
* `CompactLowerExpansions` requires exact identities for the lower integrals on compact quotient classes, including the changes of chart and compatibility on height components of the almost compact corrections.
* A bijection from `Option H` indexes the proper terms. The term at `none` matches the source and every `some i` matches its specified strictly intermediate Levi. `MatchesGermChart` requires equality of the embedded ranges, a linear equivalence of geometric input spaces intertwining the upper rows, and eventual identification of the lower inputs under that equivalence. Thus only geometric values of the extensions of the rows enter the identification.

This criterion derives the top term without a regular stabilization hypothesis. It does not construct the lower charts or compare the ordinary and endoscopic integrals. Arthur's reference to [A11] specifies the formula being sought. The argument uses the invariant subtraction in Arthur, *The invariant trace formula I*, §2, (2.1), p. 332. The expansion modulo orbital integrals in (2.5), p. 334, would lose the diagonal information. The point and height inputs are motivated by Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.2(2), pp. 185–186, II.1.5(1), pp. 194–196, and II.1.6–7(1), pp. 197–198. The geometric carrier version of the multiplier law is the one in `CompactHeightAction`.
