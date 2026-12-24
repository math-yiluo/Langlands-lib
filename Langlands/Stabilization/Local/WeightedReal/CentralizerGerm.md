# Centralizer roots on positive rational rays

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.2, p. 567 (3)–(4), use the coefficient at
$\exp(H_L)$ for a system of functions $B$. `CentralizerGermStatement`
computes this chamber value in the real logarithmic algebra of V.6.1,
pp. 564–565, starting from the product of II.1.9, pp. 209–211 (3).

Use a common Euclidean realization as in `Weighted.centralizerProduct`.
Let $R$ denote the ambient roots and $K\le L\le a$ the split spaces
of the three Levis in reverse order. Let $T$ be the centralizer roots
with their scales already incorporated and $\rho$ the vector system on
$T$. The input conditions require each $\rho(\delta)$ to be a multiple
of $\delta$ and each distinct nonzero restriction $\beta$ of $T$ to $L$
to lie on a positive rational ray of an ambient restricted root.
The statement treats the chamber calculation separately from obtaining
these inputs from the pole tests and the geometry of a centralizer.

Write $q_\beta\beta$ for the sum of the projections of all $\rho(\delta)$
over $\delta|_L=\beta$. The assertion gives such scalars and an assignment
$\beta=m_\beta v_\beta$ with $m_\beta\in\mathbb Q_{>0}$ and $v_\beta$
a nonzero restricted ambient root. For any such choices `rayLog` is
\[
 w_\alpha(H)=\sum_{v_\beta=\alpha}q_\beta m_\beta
 \log\left|e^{\beta(H_L)}-e^{-\beta(H_L)}\right|_{\mathbb R}.
\]
The sum ranges over distinct nonzero restrictions, once per restriction.
The different logarithms on one ray retain their own scales. On the
regular domain the projected heights avoid the centralizer walls and
each $w_\alpha$ belongs to the logarithmic algebra.

`centralizerLeviValue` takes the regular spectral limit of the chamber
sum for `centralizerProduct` with the real exponential bases. Let $U$ be
the nonzero restrictions to $L$ of the roots of $R$ vanishing on $K$.
With $n=\dim L-\dim K$, `rayGramSum` gives the value
\[
  \sum_{J\subseteq U,\ |J|=n}
  \sqrt{\det(\langle\alpha,\alpha'\rangle)_{\alpha,\alpha'\in J}}
  \prod_{\alpha\in J}\frac{w_\alpha(H)}{2}.
\]
This uses both signs and the half spectral parameter as in
`Weighted.Expansions.RootExpansionStatement` for II.1.5, p. 194,
and II.3.2, pp. 281–282. The equality to the original chamber value
makes the sum independent of the assignment. The value belongs to
`logFunctions` and equals one on the diagonal $K=L$.
