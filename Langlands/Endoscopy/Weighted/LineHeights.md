# Recovering the segment from a relative line

The transverse calculation of Halleck-Dubé, Lemma 16.22, pp. 161–164,
gives a segment along a projected coroot. This module gives an alternative
criterion for the segment shape using positivity of the orthogonal set.
It separates this shape from the numerical calculation of the rank-one
integral.

`HeightBlock.DifferencesIn` says that almost everywhere on the support
of each summand every pair of chamber heights differs by a vector of a
specified subspace. Suppose it is a line with nonzero generator $x$ in
the base flat. `endpoints_of_line` takes chambers maximizing the pairings
with $x$ and $-x$. Their heights are separated by $t x$ for some $t\ge0$.
Take a regular point $p$ in any chamber. According to the sign of
$\langle p,x\rangle$, one or the other extreme height maximizes the
pairing with $p$. The equality case in `WeightProjection.gallery`
identifies that height with the height of the chosen chamber. This
proves equality of the ranges, including when the extremes coincide.

`HeightBlock.segmentHeights_of_line` chooses the parameter pointwise
where the endpoint description holds. `LeviBlock.segment_of_line`
applies the result when the line is the relative space of a Levi `N`.
By `LeviBlock.value_of_segment`, the first moment times $\|x\|$ is
exactly the value at `N`. Thus the mass and this one integral give both
scalars in the segment description. The proof uses the integrals of
the admissible block via almost-everywhere equality of the integrands.
