# The two kinds of fixed positions for an exceptional root pair

This module derives the decomposition of the fixed positions used in
the one-dimensional calculation of Halleck-Dubé, Lemma 16.21,
pp. 159–160. It uses `PairPoleCoordinates`, `PairPoleStrata` and
`PairPoleTransport` over the inertia fixed field $L$. Write $K$ for
the integral Levi subgroup there.

Membership in `positions` is invariant under multiplication on the right
by $K$. The upper-root description is a condition on the coset, and the
semilinear translates preserve equality of cosets because Galois
preserves $K$. Thus a fixed coset may be tested on any representative.

For a torus point, the upper-root parameter zero witnesses the bound
on the pole. For a torus point times a lower simple pole, the change
to the upper root gives a witness with the same pole. Consequently in
both forms only the fixedness test remains. Conversely, in the upper-root
description the parameter is integral or a simple pole. The integral
case gives the torus coset itself. In the other case `upper_lower`
absorbs a coroot value into the torus factor, giving `cases_of_mem`.

The set `representatives` consists of the positions of these two forms.
By `mem_iff_representative` the union of their right translates by $K$
is exactly `positions`. This description allows multiple representatives
of a coset.

If the toral coordinates are unramified and the exceptional root has
valuation one, `support_cases` gives necessary conditions for the base
support. In the torus case the displacement includes the exceptional
coroot factor. In the lower simple-pole case the integral displacement
condition involves just the class offset and the transported torus point.
