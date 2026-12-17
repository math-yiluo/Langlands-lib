# Jet images of root valuation strata

Theorem 8.2.2(1–2) of Goresky–Kottwitz–MacPherson, *Codimensions of
root valuation strata*, p. 19, gives the cutoff for admissibility and
the codimension of a nonempty stratum. Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §5.7, pp. 102–103, uses these conclusions on the
split quotient. This module separates the constructible image calculation
from the question of local closedness.

Write $\ell=\operatorname{ord}(w)$, let $m_i$ be the orders in $u$ for
$t=u^\ell$, and let $c$ be the codimension of the fixed space on the
Cartan. `stratumIndex` computes
$$
e=\frac{\sum_i m_i+\ell c}{2\ell}
$$
by natural number division. For a nonempty stratum with primitive
$\zeta$, `StratumIndexStatement` asserts exact division and identifies
$e$ with the order of the twisted Jacobian, as in Lemma 8.2.1, p. 18.
Opposite roots have the same order, so $2m_i\leq\sum_j m_j$ and
$m_i\leq \ell e$. In particular $N>2e$ ensures that every exact root
order can be tested on the source already at level $N-e$.

`jetStratum` takes the union of the images on scheme points obtained
using all lattice and twisted bases. `StratumJetsStatement` asserts
that at each $N>2e$ any one choice gives this same constructible,
irreducible set. Its rational points detect membership of arcs in
the stratum and the stratum is $N$-admissible. Its codimension is
$$
\operatorname{linearCost}(\alpha,w,\zeta,m,\ell N)+e .
$$
Here the linear cost counts the independent vanishing conditions on
the twisted Cartan. The contribution $e$ comes from the dimension of
the jet fibres over the image, as in the polynomial lifting calculation
of §§10–11.
