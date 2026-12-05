# Standard position of a coordinate function

The module `Langlands.Covering.KazhdanPatterson.KPStandardPosition` contains the combinatorics
that puts a function of the coordinates \(1,\dots,r\) into standard position for the standard
Levi subgroups of \(\mathrm{GL}_r\). The simple roots are indexed by `Fin (r - 1)`; the root
\(t\) has coordinates `rootLow t` \(=t\) and `rootHigh t` \(=t+1\). For a set \(L\) of simple
roots, `kpBlock L` sends a coordinate to its block of the standard Levi of \(L\).

## Declarations

- `IsIntervalValued f`: each value of \(f\colon\{1,\dots,r\}\to X\) is taken on an interval, that
  is, \(f(a)=f(b)\) and \(a\le k\le b\) imply \(f(k)=f(a)\).
- `equalValueRoots f`: the set of simple roots \(t\) with \(f(t)=f(t+1)\).
  `mem_equalValueRoots` unfolds membership.
- `kpBlock_equalValueRoots_eq_iff_of_le`: for \(a\le b\), the coordinates \(a\) and \(b\) lie in
  one block of `equalValueRoots f` exactly when \(f\) is constant on \([a,b]\). This combines
  the Library's `kpBlock_eq_iff_of_le` (every root between \(a\) and \(b\) lies in the set) with
  an induction along the interval.
- `kpBlock_equalValueRoots_eq_iff`: if \(f\) is interval-valued, two coordinates lie in one block
  of `equalValueRoots f` exactly when \(f\) takes the same value on them. Hence the blocks are
  the level sets of \(f\).
- `exists_perm_isIntervalValued`: for every \(f\), some permutation \(w\) makes \(f\circ w\)
  interval-valued. Let \(\kappa(i)\) be the least coordinate \(j\) with \(f(j)=f(i)\), so that
  \(\kappa(i)=\kappa(j)\) exactly when \(f(i)=f(j)\). Mathlib's `Tuple.sort κ` is a permutation
  \(w\) with \(\kappa\circ w\) monotone (`Tuple.monotone_sort`). If \(f(w a)=f(w b)\) and
  \(a\le k\le b\), monotonicity squeezes \(\kappa(w k)\) between two equal values.

## Use

For a character of the centre of the covered torus of a Kazhdan–Patterson cover, the Weyl group
acts on its coordinate characters. After a permutation into standard position, the stabilizer
is the Weyl group of the standard Levi of `equalValueRoots`; see
`KPPrincipalSeriesEndomorphismReduction`.

## Provenance

These are elementary facts about the symmetric group and the block structure of standard Levi
subgroups. They are derived here and have no separate literature counterpart.
