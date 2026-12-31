# Fixing an incident position

`Chart.alcoveFixer_le_fixer` proves that the pointwise fixer of the alcove
of a regular position `p` fixes any position `v` in its closure. This is
the inclusion needed for the two incident alcoves in the proof of
Waldspurger 2009, Proposition 4.5, pp. 1780–1781. Here it follows directly
from the segment condition `Transport.InClosure` in `FacetIwahoriHecke`
and the geometric inequalities `Chart.splitBound` in `FacetBase`.

For rational `0 < s ≤ 1`, the point `w = (1-s)v + sp` has the same
position equations. Every point of the segment from `p` to `w` has a
strictly positive coefficient of `p` when written as a convex combination
of `v` and `p`. A wall containing such a point would force the point to
equal `v` by the closure condition, hence `p = v`, contrary to regularity
of `p` on that wall. This proves `Transport.InClosure.towards`.

Fix a rational depth `d` and choose rational `q < e < d`. For sufficiently
small positive `s` the depth `e` bounds at `w` lie between the depth `d`
and depth `q` bounds at `v`, simultaneously on the finite set of roots.
The toral bounds are independent of the position. Since the adjoint action
preserves the depth `e` bounds at `w` in both directions, the depth `d`
bounds at `v` imply the depth `q` bounds there after applying the action
or its inverse. Density of the rationals recovers the bounds at `d` from
those at every `q < d`. Vanishing of the valuation height follows from
fixing `p`.
