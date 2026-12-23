# Computing every Levi face from two heights

Halleck-Dubé, Lemma 16.22, pp. 163–164, uses a transverse root and
the corresponding one-dimensional weight in (16.4.4). This module
derives the face calculation for an arbitrary direction from the
orthogonal set and the two endpoints. It leaves the local description
of the heights and the numerical moments as hypotheses.

For a block `B`, `B.Segment x m z` specifies mass `m` and, almost
everywhere on the support of each summand, a pair of heights
$y,y+t x$ with $t\geq 0$. The translate and the parameter can vary
with the point. The first moment of $t$ against the block coefficients
and measures, multiplied by $\|x\|$, is `z`.

`leviFaceWeight_segment` treats a face with positive relative dimension.
If the direction lies in its relative space, pairing with the vector
defining the face is constant on the heights. Each endpoint thus
maximizes that pairing. `WeightProjection.exists_chamber_eq_of_isMax`
realizes each by a refining chamber, so `projectedWeight_endpoints`
gives length in dimension one and zero in higher dimension. Otherwise
all differences of refining heights vanish. Indeed they lie in the
relative space by `WeightProjection.sub_mem_faceOrthogonal`, and each
is a multiple of the direction. The projected weight of a point is zero
in positive dimension.

`LeviBlock.value_of_segment` uses face descent and integrates these
values, ignoring points where the coefficient vanishes. The result is
`m` at the bottom, `z` at every relative line containing `x`, and zero
elsewhere. This also allows coincident endpoints.
