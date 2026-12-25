# Proof of the invariant descent formula (1.4)

The module `Langlands/Stabilization/Geometric/Descent/InvariantDescentProof.lean` proves `invariantDescent : InvariantDescentStatement`, the statement of [InvariantDescent](InvariantDescent.md). It is the summation in James Arthur, *A stable trace formula II. Global descent formulas*, §1, pp. 12–13, (1.4), which starts from the expansion of the elliptic coefficient after central projection in *A stable trace formula I*, §2, pp. 27–30, (2.6). Arthur obtains (1.4) by grouping the terms of (2.6) according to the rational semisimple conjugacy class of their image in the quotient. The Lean proof does the same.

## Setting

Fix the data of the statement: a global central extension $q$ of $G$ by an induced central torus with quotient $Q$, an admissible label $e$ in the ordinary elliptic set, levels $K$ hyperspecial outside a finite set $S$ that contains the archimedean places, an expansion `Y : InvariantExpansion A e K` and choices `Z : InvariantSum A e K` with `Z.Compatible Y`. The expansion has a finite index set $I$, a row of mass $m_j$ for each $j \in I$, and a map `Y.index` from $I$ to the rational fibre, the rational semisimple classes $c$ in $Q$ that map to the semisimple class of $e$. Write $w(c)$ for `Z.weight c`, the ellipticity and outside-level indicator at the chosen representative of $c$, and $b(c)$ for `Z.inner c`. The hypothesis `Y.Projects C` says $a_{\mathrm{ell}}(e) = \sum_{j \in I} m_j$, and `Z.value` is by definition `rationalDescentSum`, the sum $\sum_c w(c)\,b(c)$ taken as a `finsum`.

## The two auxiliary hypotheses

`InvariantSum.fibre_sum` assumes two facts about the components. Both are proved in the Library and hold without further hypotheses here.

1. The quotient weight is a class function: for every component $Q_j$ of $Q$ and conjugate rational points $x, y$ of $Q_j$, the indicators at $x$ and $y$ for the levels `Z.levels j` agree. This is `invariantWeight_eq_of_isConj` (module `WeightConjugation`), applied to `Z.levels j`.
2. Ellipticity passes through the central quotient: for every component $G_i$ and every rational point $s$ of $G_i$, $s$ is elliptic in $G_i$ exactly when its image is elliptic in $Q_{q(i)}$. The theorem `CentralExtension.componentQuotient` gives the central quotient structure on the component map of the underlying central extension `q.toCentralExtension`. `CentralQuotient.isElliptic_iff` (module `EllipticQuotient`) gives the equivalence for it from `RationalComponentRatioStatement`, which is a hypothesis of the statement. It needs no semisimplicity of $s$, so the semisimplicity premise in this hypothesis of `fibre_sum` is not used.

## The fibrewise identity

With these two facts, `Z.fibre_sum` applied to `Z.Compatible Y`, `RationalComponentRatioStatement`, the archimedean places in $S$ and the hyperspecial levels gives, for every class $c$ of the rational fibre,
$$\sum_{j \in I,\ \mathrm{index}(j) = c} m_j \;=\; w(c)\, b(c).$$
When $w(c) = 0$ both sides vanish by the support factor of the raw formula. Otherwise the representatives above $c$ are reindexed by the rows of the chosen descendant term and evaluated by `selection_sum`. The page [InvariantSum](InvariantSum.md) describes this argument.

## Regrouping

`rationalDescentSum_of_expansion` (module `RationalDescentSum`) takes the finite index set $I$, the map `Y.index`, the masses $m_j$ and the function $b$, together with the fibrewise identity above. It returns two facts. The support of $c \mapsto w(c)\,b(c)$ lies in the image of $I$, so it is finite. And $\sum_{j \in I} m_j$ equals `rationalDescentSum` of $b$, which is `Z.value`. The first fact is the first conclusion of the statement. Composing the second with `Y.Projects C` gives
$$a_{\mathrm{ell}}(e) \;=\; \sum_{j \in I} m_j \;=\; \sum_c w(c)\,b(c),$$
which is the second conclusion. Finiteness of the whole rational fibre is never used: only the weighted terms are shown to have finite support.
