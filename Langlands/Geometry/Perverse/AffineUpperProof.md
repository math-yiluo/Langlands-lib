# Affine right t-exactness by Artin vanishing

`affineUpper` proves [the upper middle bound](AffineUpper.md) at every integer cut by applying `affineUpper_of_artin` to [relative affine Artin vanishing](AffineArtinProof.md). This uses the stated stability of the direct image on bounded constructible complexes. It needs no extra vanishing hypothesis.

`affineUpper_of_artin` deduces `AffineUpperStatement` from `AffineArtinStatement`. The latter is the estimate for one ordinary degree with the dimension of the whole source in the bound.

## Ordinary truncations

`le_ordinary_parts` considers a distinguished triangle whose left term is in ordinary degrees at most $b-1$ and whose right term is in degrees at least $b$. In each degree one side has zero cohomology and the map between the other side and the middle term induces an isomorphism on cohomology. Applying the geometric fibre functor gives the upper middle bound on each side from that on the middle term.

`ordinaryStep` lifts the ordinary truncation triangle at this cut to the bounded constructible category using `ordinary_truncations` and the shift comparison of the inclusion. If the input lies in degrees $[a,b]$, the left term lies in $[a,b-1]$ and the right term in $[b,b]$.

`le_of_ordinary_degrees` starts with ordinary upper bound $n$ from `ordinary_of_le` and any ordinary lower bound from boundedness. Induct on the length of the interval, splitting off the last possible cohomology each time. A triangulated functor carries the truncation triangle to a distinguished triangle. The upper middle bound on the two ends implies the same bound on the middle term by `isLE₂` for the target t-structure.

## Passage to the support

For an object concentrated in degree $b\le n$, `dim_closedSupport_le` bounds the dimension of the reduced closed support by $n-b$. Pullback to that closed subscheme preserves concentration, by geometric detection of zero cohomology sheaves and the stalk comparison for immersions. The closed adjunction unit is invertible by `closedSupport_subset_iff_isIso`. Composing the two direct images therefore identifies the direct image of the original object with that of its restriction along the composite map. The latter is affine, so the single degree estimate gives the bound $b+(n-b)=n$.

Finally, the direct image is triangulated as the right adjoint of the triangulated pullback. The middle truncation theorem supplies the t-structure on the target. Thus the argument by ordinary truncations applies to this functor.
