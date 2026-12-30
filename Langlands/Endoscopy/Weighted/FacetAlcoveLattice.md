# Strict depth zero on an alcove

These lemmas relate `Transport.SameAlcove` in `FacetIwahoriHecke` to
the rational Lie lattices in `FacetReduction`, using the literal
depth-zero occurrence condition of `Transport.IsWall`.

Suppose $X$ lies in the strict depth-zero lattice at $v$ but fails a
strict bound at $w$. Its toral bounds are independent of the position.
For each failing root $a$ take the parameter at which the affine cut
$-a(v+s(w-v))$ reaches the valuation of the corresponding coefficient.
The valuation is finite and this parameter lies in $(0,1]$. At the
least such parameter $X$ satisfies all weak bounds, including the toral
ones. The leading term of $X$ has a nonzero coordinate at a root
achieving the minimum. By `Chart.Realizes.leading_range` this gives
an occurrence in the common depth-zero grade. The level is proper
because $v$ lies outside it. Hence the segment meets a wall.

This proves `Chart.Coordinates.strict_zero_le_of_sameAlcove`, and
reversing the segment gives `strict_zero_eq_of_sameAlcove` in the
same namespace. The chart only has to realize the transport.

`Chart.Coordinates.strictZeroDepths` is the set of positive rational
depths whose weak lattice equals the strict depth-zero lattice at a
given position. To show this set contains an interval $(0,\epsilon]$
(`exists_Ioc_subset_strictZeroDepths` and `exists_lattice_eq_strict_zero`),
enlarge the uniform denominator of
`denominatorStatement` to clear all depth-zero cuts at the position in
question. Each strict inequality then has a gap of at least one step
of the enlarged grid. Thus every sufficiently small positive rational
depth gives the strict depth-zero lattice. Taking the smaller of the
two upper bounds proves `lattice_eq_of_sameAlcove`.
