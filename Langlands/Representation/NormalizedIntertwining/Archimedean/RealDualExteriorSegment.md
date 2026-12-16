# Exterior support of a centered real discrete segment

`realDualExteriorSegment` proves `RealDualExteriorSegment`. Let $\delta$ be
an irreducible admissible discrete block of rank two with induced parameter
of exponent $D$ and weight $w\ge 2$. Let $J$ be a segment quotient of length
$r=k+1\ge 2$ starting at $-k/2$. For a complex trace twist $c$ write

$$
u=D+w/2+c+k/2,\qquad v=D-w/2+c+k/2.
$$

For every exterior degree $p$ and every supported exponent multiset $l$ on
$J$ tensored with the twisted dual exterior power, the following hold.

* Each entry is $u$ or has real part at most $\Re u-1$.
* If all entries have real part at most $\Re u-1$, exactly one is $u-1$,
  all others have real part at most $\Re u-2$, and $p\ge r$. If also $p=r$,
  the multiset consists of the two descending strings of length $r$ starting
  at $u-1$ and $v$, with multiplicities.

This is a support estimate for exterior translation in the real segment
argument of Mœglin and Waldspurger, §I.7. The proof supplies the length-two
hypothesis of `realDualExteriorUpper`. `discreteDoubleWall` identifies the
centered descending induction via `exists_realInducedEquiv` with the standard
module of two discrete blocks of exponents $D+1/2,D-1/2$. Pulling back the
functional of `Wall.realDoubleWallStandard` preserves nonvanishing and the
first lower-root equation. The diagonal equations include the usual shift
by the half-sum of positive roots.

`realDualExteriorHead` now gives an exterior selection in which selecting
position one forces selection of position zero. Swapping positions two and
three in both the exponent vector and the selected indices leaves the
multiset unchanged. Thus `wall_count` from `RealDualExteriorWall` excludes
a repeated upper value after lowering. Finally `realDualExteriorSingleton`
and `realDualExteriorUpper` give the estimate for every stated length.
