# Testing weights of a filtered perverse object

Let $X$ be a separated scheme of finite type over a finite field $k$,
let $\ell$ be invertible in $k$, and fix an embedding
$\iota:\overline{\mathbf Q}_\ell\hookrightarrow\mathbf C$.

`ArithmeticWeightFiltration` of a complex $K$ in perverse degree $n$
means that there are finitely many steps from $F_0=0$ to $F_m=K$.
Each step is a distinguished triangle

$$
F_j \longrightarrow F_{j+1} \longrightarrow Q_j \longrightarrow F_j[1],
\qquad 0\le j<m .
$$

All terms $F_j$ and all factors $Q_j$ are concentrated in perverse
degree $n$. Each $Q_j$ is arithmetically pure of weight $a_j$ as a
complex, with the $a_j$ nondecreasing. The sequences in Lean are
indexed by natural numbers. Only the first $m$ steps are used, and the
weights may be continued constantly after the last one. The case $m=0$
allows the zero object.

For such $K$ and any real $w$, `FilteredWeightTestStatement` gives
two characterizations in the arithmetic derived category.

* $K$ has weights at most $w$ if and only if all maps $K\to M$ vanish
  for every $M$ in perverse degrees at least $n$ with weights at least
  some $v>w$.
* $K$ has weights at least $w$ if and only if all maps $M\to K$ vanish
  for every $M$ in perverse degrees at most $n$ with weights at most
  some $v<w$.

The filtration is a hypothesis. Its form is motivated by the weight
filtration in Beilinson, Bernstein and Deligne, *Faisceaux pervers*,
Astérisque 100 (1982), Theorem 5.3.5 and Lemma 5.3.6, printed pp. 136–137.
The tests combine the arithmetic vanishing in `PerverseOrthogonalityStatement`
with the observation that an excessive final weight gives a quotient
and an insufficient initial weight gives a subobject. This is the
quotient argument of Corollary 5.3.7, printed pp. 137–138, and its
dual, allowing repeated weights and zero factors.
