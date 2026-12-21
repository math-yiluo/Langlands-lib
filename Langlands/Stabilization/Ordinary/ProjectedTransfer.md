# Evaluating finite transfer on a restriction of the source tests

Fix `D : TransferData T` and a finite set of places $V$. Write $A$ and $B$
for `T.source.At V` and `T.target.At V`. Both tensor products treat the
infinite places as a single block. The following construction is derived
from the product matching equations in `Endoscopy.Global.MatchingTensor`
and the quotient map `TransferData.transferAt` in
`Endoscopy.Global.AdelicTransfer`.

For a strongly regular product row $j$, let $a_j$ be `sourceRow D V j`,
the product of the local transfer rows, and $b_j$ be `targetRow D V j`,
the product of the stable orbital evaluations. Finite matching of $f,g$
implies $a_j(f)=b_j(g)$ for every such $j$.

Consider a linear restriction $r:A\to X$, a linear evaluation $v:B\to Y$
and a subset $s$ of these rows. `Compatible s r v` requires

$$
  \ker r\ \subseteq\ \bigcap_{j\in s}\ker a_j,\qquad
  \bigcap_{j\in s}\ker b_j\ \subseteq\ \ker v .
$$

For instance one can seek to use rows on a given height domain, taking
$r$ to be restriction to that domain and $v$ to be evaluation after
restriction on the target. The inclusions are hypotheses. In particular
one must justify the sufficiency of the chosen strongly regular rows for
the target distribution.

`Compatible.eq_of_match` compares two matching pairs with the same
restriction. Subtracting their rows gives zero on $s$ by the first
inclusion, so the second gives equality of the values. This implication
requires no transfer existence theorem. `Compatible.eq_of_class` follows
from the second inclusion and `OrbitalFamily.classAt_eq_iff`. Consequently
`Compatible.stable` evaluates the stable tensor quotient by taking a linear
section of the surjective class map. `stable_apply` shows that this gives
the original value on every representative.

With `H : D.Hypotheses`, `Compatible.pull` composes this evaluation with
finite transfer and the source class map. The graph theorem identifies
its value on any matching pair. When $V$ contains the exceptional set,
`TransferData.existsAt` provides a match for every $f$. The comparison of
pairs therefore shows that `pull` is constant on fibres of $r$.
`Compatible.onRange` descends it along the surjection onto $\operatorname{im}r$.
`onRange_match` gives its value $v(g)$ at $r(f)$ for every match, and
`unique` proves that these equations determine the map by taking a
preimage and a match at each point of the range.

All assertions are at the fixed set $V$. They leave open which tests
belong to the range and how to compare ranges at different levels.
