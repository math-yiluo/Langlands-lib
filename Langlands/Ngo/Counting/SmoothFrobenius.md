# Density of Frobenius powers on smooth schemes

Let $S$ be smooth and connected over a finite field $k$, with a geometric point $t$ valued in $\bar k$. For each finite point $x$ of $S$, choose a natural number $N(x)$. In the automorphism group of the finite étale fibre functor at $t$, the union of the conjugacy classes of
\[
\operatorname{Frob}_x^m,\qquad x\in S_{\mathrm{fin}},\quad m>N(x),
\]
is dense. Here $\operatorname{Frob}_x$ is geometric Frobenius in the degree of $x$, transported along a path. This form of density, using all sufficiently large powers at each point, is suited to the comparison over finite extensions in Ngô §8.8.3.

Indeed, every finite étale Galois cover is connected. Theorem `hasTwistedPoint_of_smooth` realizes each of its deck transformations at a twisted point. This proves `twistedPointCondition_of_smooth`, so the finite quotient criterion `dense_frobeniusPowerClasses_iff` gives the assertion for every $N$.

For two lisse sheaves with a monodromy equivalence at $t$, `common_lisseModel_iff_eventually` equates the existence of a common semisimple lisse model with equality of the two traces at each finite point for all sufficiently large $m$. One direction takes zero cutoffs, the other chooses a separate threshold for each $x$ and applies `common_lisseModel_iff_powerTrace`.

When the structure morphism is quasi-compact, smoothness gives a regular locally Noetherian scheme and quasi-compactness gives compactness of its underlying space. Thus `smoothMonodromy` can use the monodromy equivalence for a connected regular Noetherian scheme. The resulting criterion `smooth_common_lisseModel_iff` requires no separate density or equivalence hypothesis. Any two models of the respective sheaves are then isomorphic under eventual trace agreement, by uniqueness applied twice through the common model.
