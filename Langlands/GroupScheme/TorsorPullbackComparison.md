# Torsor points under pullback

For a group scheme $G$ over $S$, a left `FppfTorsor G` denoted by $P$,
$b:T\to S$, and $Z$ over $T$, `P.pullbackPointsEquiv b Z` identifies
maps $Z\to b^*P$ over $T$ with maps $Z\to P$ over $S$. On underlying
schemes this is composition with the first projection. It is natural in $Z$
and respects equivariant isomorphisms of torsors.

`pullbackPointsEquiv_smul` compares the action on both sides, using
`GroupScheme.baseChangePointsEquiv` for the acting group. The proof uses
the adjunction `Over.mapPullbackAdj` that defines the point equivalence.
The transpose of a pair followed by the monoidal comparison is the pair of
the transposes, as seen by composing with each projection. Naturality of
the adjunction with respect to the action morphism gives the claim.

## Identity and composition

`P.pullbackId` identifies the pullback along the identity with $P$ after
transport along `GroupScheme.baseChangeIdIso`. Given $f:T\to S$, $q:U\to T$
and $r:U\to S$ with $q\mathbin{\gg} f=r$, `P.pullbackComparison f q r h`
identifies $q^* f^* P$ with $r^* P$ after transport along
`GroupScheme.Descent.pullbackComparison f q r h G`. The lemmas with
suffixes `hom_fst` and `inv_fst` express compatibility of both directions
with projection to the original torsor.

These comparisons lift Mathlib's `Over.pullbackId` and the inverse of
`Over.pullbackComp` to the torsor groupoids. To check equivariance the
proof compares the point equivalences in one step and in two steps. The
isomorphism of test schemes comes from `Over.mapComp`. The corresponding
identity for group points is `baseChangePointsEquiv_base_comp`. Together
with the action calculation these identities give equivariance by
cancelling the test isomorphism. The identity case uses
`baseChangePointsEquiv_id` in the same way. Naturality on torsor arrows
then follows from naturality on the underlying schemes, giving
`pullbackIdNatIso` and `pullbackComparisonNatIso`.
