# Choosing the two charts of a cut

`Langlands.Endoscopy.CoTempered.chartCuts` proves
[`ChartCutsStatement`](ChartCuts.md). It is `chartCutsOf` applied to
[`leviCut`](LeviCutProof.md), the proof of
[`LeviCutStatement`](LeviCut.md). The theorem `chartCutsOf` derives
`ChartCutsStatement` from `LeviCutStatement`: given a system of charts $Y$
satisfying `MiddleKeys`, co-temperedness of residual keys,
`ChartPermutations` and `ChartDescent`, it constructs `Factors Y`.

## The inner and outer presentations

Let $d$ be a chart class of stages with $t+2$ GL factors. `isChart`
recovers the key $x$ in range, the actual presentation $p$ of $x$ and
the identification of the levels and of $p.t$ with those of the chart. Every
stage in $d$ is then a model `FromChart Y x p` of this chart.

`MiddleKeys` gives a key $y$ of the same family as $x$, with good types
compatible with those of $x$ and of the residual key of $p$. Its block
multiset is the residual multiset enlarged by two copies of each GL block
of $p$ except the last. Applying `LeviCutStatement` to these data gives

* an inner presentation $q$ of $y$ over the residual key of $p$, with
  $t+1$ GL factors equal in order to the first $t+1$ factors of $p$;
* an outer presentation $s$ of $x$ over $y$, with one GL factor equal to
  the last factor of $p$;
* the inequality $\deg(y)<\deg(x)$.

The key $y$ is in range. Since $x$ is in range, the degree of $x$ is at
most that of $G$, so the degree of $y$ is smaller than that of $G$. The
key $y$ is co-tempered by the hypothesis on residual keys, because it is
the residual key of the presentation $s$ of $x$, which is in range.

## Choosing the charts and the intermediate level

Two rows at the same key have the same component homomorphism, by the
pointwise correctness condition of a row. The other fields of a row are
proofs, so `sameLevel` shows that the two rows are equal and in particular
have the same level. This identifies levels of rows chosen by different
charts. Take the target level $U$ of the chart of $Y$ at $q$ as the
intermediate level. Then:

* the source level of the chart at $q$ is the source level $L$ of the chart
  at $p$, since both are rows at the residual key of $p$;
* the source level of the chart at $s$ is $U$, since both are rows at $y$;
* the target level of the chart at $s$ is the target level $M$ of the chart
  at $p$, since both are rows at $x$.

`useChart` transports the chart classes at $q$ and $s$ along these
identities and along the counts $q.t=t+1$ and $s.t=1$. This gives chart
classes $i_0$ from $L$ to $U$ and $o_0$ from $U$ to $M$, whose stages are
models of the charts at $q$ and $s$ respectively.

## Permutations and stage maps

Let $P$ be a stage in $d$. `ChartPermutations` applied to the model $P$
of the chart at $p$ gives a normalized GL permutation action on $P$.

Let $I$ be a stage in $i_0$ and $O$ a stage in $o_0$. `chartBlock` reads
off the GL blocks of a model from the underlying presentation, with the
index transported by the count equality. For $j<t+1$ the block of $I$ at
$j$ is the $j$-th factor of $q$. This is the $j$-th factor of $p$, which
is the block of $P$ at $j$. The block of $O$ at $0$ is the factor of $s$,
which is the last factor of $p$, the block of $P$ at $t+1$. The residual
key of $q$ is the residual key of $p$, and the residual key of $s$ is $y$.
With these identities `ChartDescent` gives `StageMaps P I O`.

## Source

This is the packet bookkeeping for the choice of the two parabolics in the
$u=u_i$, $t>1$ case of the proof of Lemma 6.2.1 in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §6.2, pp. 104–105
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The existence of the intermediate key, the permutation actions and the
stage maps enter through the four hypotheses of `ChartCutsStatement`.
