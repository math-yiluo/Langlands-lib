# Products with a distinguished auxiliary place

This construction specializes `MinimalProducts` to the finite factors of
`SourceFactor` in the minimal Levi case of Arthur, *A stable trace formula
III. Proof of the main theorems*, §5, Corollary 5.2, pp. 71–73. Each
finite factor has a prescribed set of allowed spectral labels. In the
application at the additional place this can be the unramified component.

`SourceProducts V` has one factor for each index in `V`, a distinguished
index `aux` and a set `S` subject to the single-zero condition. The
remainder outside the parabolic components must satisfy the double-zero
condition at `aux` and the single-zero condition at the other indices in
`S`. These are the bounds treated by `SourceFactor.Expansion.auxiliary`
and `SourceFactor.single`. The construction itself does not need a
finiteness assumption on `V`. Applications of `MinimalProducts.eliminate`
use finite `V`.

The index type of `tests` is `Option V`. At `some i` the space consists
of the allowed tests at `i`. At `none` it is a separate vector space `E`
for the remaining factors, for example the archimedean part. The local
conditions `K`, `D`, the parabolic spaces `par` and the height projections
`cut` use the specified finite factors. At `none` the conditions are
vacuous and the projection index is empty.

`remainder` and `localTarget_eq` identify the ambient bound and its
restriction to the allowed space by cases on the place. `minimal`
then uses finite recovery by height cuts for each individual test and
`Remainder.cover` on each window. The possible places for a double
zero are all the finite indices. For the stable case `lifted` takes a
regular normalization and an orbital fibre factorization of the global
product against the rational orbital rows at each free height. It uses
`Stable.fixed` and `Stable.cover` to verify the other requirements of
`MinimalProducts.Lifted`. This leaves the global factorization and
spectral inputs for a particular product map to be established separately.
