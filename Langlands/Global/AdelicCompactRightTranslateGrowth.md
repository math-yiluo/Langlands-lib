# Uniform derivative growth for compact families of infinite right translates

The module `Langlands.Global.AdelicCompactRightTranslateGrowth` (namespace
`Langlands.Automorphic.GroupSchemeFunctions`) works over a number field \(F\) with an affine
group scheme \(G\) over \(F\), smooth of relative dimension \(d\), with the commutator calculus
hypothesis `AdelicDifferentialCommutator`, so that the complexified enveloping algebra \(U\)
of \(G(F_\infty)\) acts on plot-smooth functions on \(G(F_\infty)\) by right differentiation
(`plotSmoothEnvelopingAction`). Let \(\rho\) be a matrix representation of \(G\) of positive
size, with adelic height \(\lVert\cdot\rVert\) (`adelicHeight`). Points of \(G(\mathbb A)\) are
written \((x,b)\) with \(x \in G(F_\infty)\) and \(b \in G(\mathbb A_f)\) (`AdelicGroupPoints.pair`).

## Statement

`exists_uniformGrowth_plotSmoothRightTranslation`. Let \(b \mapsto f_b\) be a family of
plot-smooth functions on \(G(F_\infty)\) indexed by \(G(\mathbb A_f)\), and let \(r \geq 0\).
Assume that for every \(a \in U\) there is \(M \geq 0\) with
\[
  |(a f_b)(x)| \leq M\,\lVert (x,b)\rVert^{r}
\]
for all \(b\) and \(x\). Then for every \(a \in U\) and every compact set
\(C \subseteq G(F_\infty)\) there is \(B \geq 0\) with
\[
  |(a\, R(g) f_b)(x)| \leq B\,\lVert (x,b)\rVert^{r}
\]
for all \(g \in C\), all \(b\) and all \(x\), where \(R(g)\) is right translation by \(g\)
(`plotSmoothRightTranslation`).

## Proof

Right translation intertwines the action of \(a\) with that of its conjugate:
\((a\,R(g)f_b)(x) = (\operatorname{Ad}(g^{-1})a\, f_b)(xg)\)
(`plotSmoothRightTranslation_envelopingAction`, `adelicEnvelopingConjugation_apply_inv`).
By `adelicEnvelopingConjugation_expansion`, there are finitely many fixed elements
\(u_j \in U\) and continuous functions \(c_j\) on \(G(F_\infty)\) with
\(\operatorname{Ad}(h)a = \sum_j c_j(h)\,u_j\) for all \(h\). On the compact set \(C\) the
coefficients \(c_j(g^{-1})\) are bounded by constants \(K_j\), and the heights of the points
\(g \in C\), viewed in \(G(\mathbb A)\), are bounded by a constant \(A_1 \geq 1\)
(`continuous_adelicHeight`). Submultiplicativity of the height (`adelicHeight_mul_le`) gives
\(\lVert (xg,b)\rVert \leq A_1 \lVert (x,b)\rVert\). Hence
\[
  |(a\,R(g)f_b)(x)| \leq \sum_j K_j M_j \lVert (xg,b)\rVert^{r}
  \leq \Bigl(\sum_j K_j M_j\Bigr) A_1^{r} \lVert (x,b)\rVert^{r},
\]
using \(r \geq 0\) and \(\lVert\cdot\rVert \geq 1\) (`one_le_adelicHeight`).

## Provenance

This is the standard fact that for a function of uniform moderate growth, the derivatives
of its translates by a compact set of archimedean points satisfy moderate growth bounds with
the same exponent and a uniform constant, because \(\operatorname{Ad}(g)\) acts on a
finite-dimensional space of the enveloping algebra with continuous coefficients. It is used
to differentiate truncated pairings along right orbits.
