# Riemann sums as the idèle norm tends to zero

Let $F$ be a number field, $\mu$ an additive Haar measure giving a fundamental domain of $F$ in $\mathbb A_F$ measure one, and $f$ a compactly supported continuous function on the adèles with values in a real Banach space. Define `jordanTheta` by
$$
\Theta_f(t)=\sum_{a\in F^\times}f(ta).
$$
Then `tendsto_jordanTheta` gives
$$
\lim_{|t|\to 0}|t|\Theta_f(t)=\int f\,d\mu.
$$
Here $t$ ranges over all idèles. The Banach space can in particular be a space of continuous functions on a compact parameter space with the supremum norm.

The proof first includes the zero term. Let $P_tf$ be the translated period of `KPRankTwoJordanLatticeAverage`. Fix a compact neighborhood $V$ of zero. Choose a nonnegative compactly supported continuous $g$ equal to one on the union of the support closure of $f$ and its sum with $V$. Compactness and continuity imply that for each $\delta>0$ and all sufficiently small $b$,
$$
\|f(y-b)-f(y)\|\leq\delta g(y)
$$
for every $y$. Outside this compact union both terms vanish for $b\in V$.

By `eventually_small_adele_representatives`, for all sufficiently small norms and every $x$ we can take $b=t(a+x)$ for some $a\in F$. Put $y=t(q+x)$ and reindex $q$ by translation by $-a$. Summing gives $\|P_tf(0)-P_tf(x)\|\leq\delta P_tg(x)$. Integrating this inequality on the fundamental domain and applying `jordanLatticeSum_average` bounds the error in the scaled sum by $\delta\int g\,d\mu$. This proves `tendsto_jordanLatticeSum`. Finally `jordanTheta_eq_sub` removes the zero term, whose scaled contribution tends to zero.
