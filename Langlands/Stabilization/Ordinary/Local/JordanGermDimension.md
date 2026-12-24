# A dimension bound from semisimple and unipotent representatives

At a finite place fix convergent orbital measures on the components of a `LocalTestData` datum. The trace map $p$ on strongly regular indices is given componentwise by a family of algebraic matrix representations trivial on the central image. Let $D$ be a finite set of simultaneous trace values. The quotient $Q$ of the orbital test space by tests vanishing on regular indices sufficiently near $D$ uses the filter `regularNear`.

`JordanGermBound` assumes finite lists $S_i(t)$ covering semisimple classes over each $t\in D$ up to conjugacy and central translation in component $i$. For each relevant representative $a$, a list $U_i(a)$ must cover the commuting unipotents under the rational centralizer of $a$. The precise cover conditions are those of `TraceJordanCover`. The conclusion is finite dimensionality and
$$
 \dim_{\mathbb C} Q\leq \sum_i\sum_{t\in D}\sum_{a\in S_i(t)} |U_i(a)|.
$$

`JordanGermDimensionStatement` gives this implication for all such data with closed central images. It also gives it directly for `TransferLevels.tests` of a global $K$-group with central torus and character, at every finite place. Convergence, triviality on the central image and the two covering conditions remain hypotheses in both cases.

The assertion combines rational Jordan decomposition with the orbit bound `TraceGermDimensionStatement`. This gives a finite-place criterion for the dimension hypothesis in the ordinary Shalika germ construction of Arthur, *A stable trace formula III*, §3, (3.3)–(3.4), using the support argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.5.1(1), pp. 119–120.
