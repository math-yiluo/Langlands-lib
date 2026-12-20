# Component values under the first Jacquet step

This module proves the parameter and character calculations of AGIKMS
§7.4 under `JacquetAscentStatement` and the identifications in
[`JacquetDataA`](JacquetStepA.md). Write $d=2x+1$ and $t=2y+1$ for the
bottom and top lengths in the string over $\rho_1$. Let $m$ be the
multiplicity at $d$.

## Inducing parameter

`JacquetDataA.run` uses the common counts and corrected values on the marked
Weil class. The alternative (4a) excludes the two exceptional cases at the
first derivative by `DerivativeSystem.first_nonzero`. Above it the counts are
one by the hypotheses on the string. With $k=(t-d)/2$ the ascent assertion
therefore produces a label at the end of the string. `runData` identifies the
result for the original inducing dual, then translates the shifted values
using membership in the original string or the support calculation for
`residualA`. The parameter loses $m-1$ copies at $d$ and one at $t$, and
gains $m$ copies at $d-2$ when $d>2$. For $d=t$ this removes all $m$
original copies at $d$. For $d=2$ the formal length zero contributes no
block. `lt_residualA` and the two degree identities give strict decrease of
the dimension.

## Ambient parameter

`JacquetMark.rule` gives the nearest-block tests `MarkRule` from `neighborSign`
for each highly non-tempered summand. If the GL label is the distinguished
Weil label, `MarkRule.marked` uses the common parity of the lengths and the
following three ranges for the GL length $n$.

* For $n<d$, an upper neighbor below $d-2$ is unchanged. Otherwise the new
  upper neighbor is $d-2$. Its new value is the old one at $d$. In the case
  where the old neighbor was already $d-2$, (4a) equates these two values.
* For $d\le n<t$, both upper neighbors equal $n$. The new value is the old
  value at $n+2$, so alternation supplies the minus sign.
* For $n\ge t$, the old value comes from $t$, using the upper rule at equality
  and the lower rule above. The new last block is $t-2$ when $t>2$ and its
  value is the old one at $t$. At $t=2$ the new support over this class is
  empty, since actual lengths are positive. The even empty rule gives one,
  equal to the old value by (4a) with the formal predecessor.

For a different Weil label, `MarkRule.unchanged` compares the two supports and
values. Only the odd empty case needs an extra argument. The ambient tempered
dual has the same counts and corrected values as the inducing dual on the
class being shortened, by restriction and the two extra GL blocks over a
different class. Applying `run` to this dual and using the ambient derivative
identification in `JacquetDataA.marks` shows that the GL value is unchanged.
The other-type alternative, where both marked generators are absent, uses
the parity exclusion in `marks`. Together these prove `JacquetDataA.sign`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Lemmas 7.1.2, 7.1.3 and 7.2.3 and §7.4, pp. 129–130,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
