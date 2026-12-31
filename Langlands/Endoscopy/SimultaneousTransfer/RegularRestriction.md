# Levi restriction under a compact regular bound

Let $A$ denote local matching data for a twisted source $X$ and auxiliary
stable space $Y$ over a characteristic-zero nonarchimedean local field.
The submodule `A.boundedClasses` consists of source orbital classes $x$
for which there exists a compact set $S$ of regular rational source points
with the following property. Whenever a strong auxiliary row $d$ admits a
matching rational regular point $p$ with nonzero evaluation on $x$, the
projection of $d$ is related to some point of $S$. The latter point need
not be rationally conjugate to $p$. Finite union of compact sets gives the
bound for sums. Scalar multiplication preserves any bound.

`mem_boundedClasses` applies to every test supported on regular points.
Its nonzero set is compact by local constancy and compact support. A
nonzero orbital integral requires some rational conjugate in this set,
since otherwise the weighted orbit function vanishes. The norm relation
persists under that conjugation. For any test representing a bounded class,
`compactRows_of_bounded` gives compact control of nonzero matching sums
using `NormData.compact_regular` and lifting projected geometric classes.

## Restriction of an individual solution

Take source and target Levi data $L,W$ and lower local matching data $D$.
Assume `RowLaws` and `LeviMatching.Compatible` for these choices.
`solves_restrict_bounded` proves that if $x$ belongs to `A.boundedClasses`
and a stable class $y$ solves all ambient equations for $x$, then the
restriction of $y$ solves **all** lower equations for the constant term of
$x$. The proof uses no `SliceVariation` hypothesis. This is a derived
restriction result for the simultaneous transfer in Mœglin–Waldspurger,
I.4.11(i), pp. 95–96. It presupposes the ambient solution.

* On a lower row with strong ambient projection, `restrict_at_strong`
  uses the source reindexing in `Compatible.sourceRow` and the two
  constant-term evaluation identities. The scalar in the abstract
  comparison `Matching.Solves.eval_restrict` is one.
* At a lower row with nonstrong ambient projection, `away_normRegion`
  excludes all norms of $S$ on a neighborhood. If any matching lower
  source integral were nonzero, openness of `activeRows` and density of
  common rows would yield a nearby common row with such an integral.
  The class correspondence `Compatible.classes` sends the witness to
  an ambient match with equal evaluation by source descent. This would
  force the projected point into the excluded norm region. Thus
  `strong_of_active` forces each lower term to vanish at the exceptional row.
* `restrict_zero` proves vanishing of the target restriction at any regular
  auxiliary Levi point with nonstrong ambient projection, without choosing
  lower matching data. Local constancy of the restricted evaluation and
  density of ambient rows allow evaluation nearby in the same exclusion
  neighborhood. A nonzero value there would give a nonzero ambient matching
  sum, hence an individual nonzero term and the same contradiction.
