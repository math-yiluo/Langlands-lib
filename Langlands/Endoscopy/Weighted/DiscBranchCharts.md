# Integral adelic cosets in closed-disc coordinates

Let `X` be smooth of relative dimension one over the algebraically closed
field `k`. Fix disc coordinates `δ`, a parameter `a`, an invariant morphism
`χ` for an action of a group scheme `G` on `V`, a Higgs object `P` over `a`,
and an open `O` in `V`. Choose `ClosedFrames`, integral frames of the bundle
of `P` on every closed disc. The test algebra is `k` itself.

Take a family of indexed local orbits with geometric integral tests and cycle
lengths `n i + 1`. `DiscBranchCharts` specifies a bijection from the closed
points of `X` to the cyclic branches, together with a `ClosedDiscChart` for
each point in its specified frame. Thus the group comparison identifies the
full integral subgroup and the geometric test at the corresponding branch
with positive loops and integrality of the translated field.

For `splitting` and `coordinates`, suppose `G` is smooth affine, `χ` is
affine, and the stabilizer evaluation for a commutative affine, flat, locally
finitely presented group scheme `J` over the invariant base presents a gerbe
on `O`. Let `rs` be an open in that base with inverse image in `O`. Choose
finitely many closed marks `s` such that `a` takes the complement into `rs`.

`regular_off` factors each unmarked disc through this complement using
`discAway` with a singleton set. The whole arc thus lies in `rs`. The
`BranchSplitting` uses the Springer equivalence at each mark and the Picard
equivalence on those unmarked discs. The latter detects the identity coset
by `unmarked_unit`. Consequently `pairEquiv` gives `coordinates`, a bijection
from the full-level cosets passing the adelic geometric integral test to the
product of the marked Springer fibres and the group of local Picard classes
with finite closed support, trivial on the marks. The normalization of the
unmarked identity allows finite support to pass in both directions.
