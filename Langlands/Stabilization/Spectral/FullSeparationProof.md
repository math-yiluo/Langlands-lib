# Proof of the full expansion over invariant pairs

The module proves `FullSeparationStatement` as `fullSeparation`. It first
derives the restricted-level hypothesis from the bundled levels.

## Uniform integrality from the bundled levels

`AdelicLevels.isRestrictedLevel` shows `IsRestrictedLevel L.L` for every
`L : AdelicLevels F G`. Of its three conditions, compactness of each $L_v$
is the field `compact`. The field `eventual` gives the condition that every
adelic point lies in $L_v$ for almost all finite $v$. The remaining condition
is uniform integrality (`IsUniformlyIntegral`) of the family that is $L_v$ at
finite $v$ and trivial at the archimedean places. That is, for every regular
function $a$ on $G$ and almost all finite $v$, every $k\in L_v$ satisfies
$a(k)\in\mathcal O_v$.

Let $K$ be `CanonicalSelectedTrace.outside L.L ∅`, the subgroup of adelic
points with trivial archimedean component and component in $L_w$ at every
finite $w$. By `compact_outside` it is compact, being the image of the
compact open level `L.away ∅` under the field `away_eq`. Its image $C$ under
the projection `finite F G` to $G(\mathbb A_f)$ is therefore a compact
subgroup. Fix a finite place $v$ and $k\in L_v$. The adelic point
`ofPlace F G (.inr v) k` has component $k$ at $v$ and $1$ at every other
place. It lies in $K$, and its finite projection has component $k$ at $v$.
Hence $L_v$ lies in `finiteLocalImage C v`, and
`isUniformlyIntegral_of_le_finiteLocalImage` gives uniform integrality.

## The full family

`fullSeparation` takes the slice from `nonempty_slice`. It bundles the
theorems `leviHeightAction`, `inducedRealization`, `inducedTransfer` and
`standardTerms` as the `ProperInputs`. The finite enumerations of the Levi
classes and of their regular classes come from `properFiniteness`, with
`leviWeylCount` for the regular classes. Applying `countedSeparation` to the
set of all pairs, with the restricted level above, gives four results: the
realizing transfer and standard return operators, integrability on both
measures, the trace-class proper fibre terms with the integral of the proper
sum, and the separation for every image label.

To bound traces over all image labels, `distinctLabels_of_zero_extension`
gives `DistinctLabels`, since `heckeLabel` extends the Hecke values by zero
off the away group. The algebraic twist preserves the canonical split
subgroup. Each induced action is trivial along the lift of the height
directions: `Datum.theta_lift` shows that the lift is fixed by the twist,
and the field `Datum.fixed` makes $\xi$ trivial on fixed points, so
`inducedSlice` applies. The restricted tensor is an adelic test function by
`restrictedSlice`. Hence `traceable_and_labelTraceBound` applies to the full
family and gives pointwise trace class together with the joint bound
`LabelTraceBound`.

`geometricSelection` shows that the twist preserves the away group. With
this, `invariantSupport` gives the vanishing of the coefficient at every
height for labels that are not invariant. It also shows that `atRadius` over
all image labels equals `atRadius` over the invariant ones. The image of the
invariant pairs is exactly the set of invariant labels in the full image.
The joint bound restricts to it along the inclusion. `fixedRadius` with the
restricted bound then gives the absolute sum over invariant pairs at every
radius. Finally, the span equality of `geometricSelection` is applied once
to the canonical action and once to each proper action, the latter through
`twistCovariant_twistOp`.
