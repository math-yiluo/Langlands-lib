# Parabolic induction of conjugation invariant measures

This is an analytic lemma for the ordinary induction of orbital distributions
in Arthur, *A stable trace formula I*, §2, pp. 30–34, using the constant-term
convention of §1, (1.7). It isolates the unweighted integration occurring
when the Levi modular factor is one on the conjugacy class in question.

`ParabolicConjugacyMeasureStatement` takes a second countable locally compact
Hausdorff group $G$ with a two-sided Haar measure, a closed subgroup
$P = M U$ with semidirect product coordinates and continuous Levi projection,
and a compact subgroup $K$ with $G = P K$. The factors $M,U$ are locally
compact and unimodular. For a conjugation invariant Borel measure $\nu$ on
$M$ finite on compact sets, and Haar measures $du,dk$, the measure
`parabolicMeasure` is the image of $(\nu\times du)\times dk$ by

$$
 ((m,u),k)\longmapsto k^{-1} m u k.
$$

The assertion is that this measure is finite on compact sets and invariant
under conjugation by all of $G$. It gives the iterated integrals with $k$
outermost for measurable nonnegative functions and $m$ outermost for
integrable complex functions. The normalization of $dk$ is left explicit.

Suppose also that $\nu$ is nonzero and carried by the $M$-conjugacy class of
$x$. A conjugation invariant measurable set in $G$ then has full induced
measure exactly when it contains $xu$ for Haar-almost every $u$ in $U$.
This reduces the support question for an induced orbital integral to the
radical parameters at a single representative. No regularity or finiteness
of the number of conjugacy classes on $xU$ is assumed.
