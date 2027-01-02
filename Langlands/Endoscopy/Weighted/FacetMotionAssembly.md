# Paired motion of torus normalizers between two fields

`normalizerPairedMotion` proves `NormalizerPairedMotionStatement`.
Use two local fields with frames over the same finite field $k$, with
`WaldspurgerGood N (ringChar k)` and `Module.finrank ℤ D.X ≤ N`.
In each field there is a smaller chart and an enclosing chart with the
given restriction. The transports agree across the fields and restrict
along the inclusions. All four charts are normalized by the same words
and have maximal apartments. Fix arbitrary coordinates for all four.

For each rational split torus normalizer in the first smaller chart,
the proof constructs **one** rational split torus normalizer in the
second smaller chart. It transfers every move between smaller positions
and every enclosing move at common positions. In both comparisons and
at every rational depth, equal leading terms give equal leading terms
after the respective actions, for the source and image lattice memberships
specified in the statement.

## Comparison at one tame pair

The graph of the action on invariant integral cocharacters supplies a relation
whose two projections cover all such cocharacters. Indeed, the split torus
normalizer conjugates these cocharacters, and the same applies to its inverse.
A point of the second field transporting every pair in this graph normalizes
the split torus by `normalizesSplitTorus_of_directions`. Evaluating the pairs
at the two uniformizers yields `MatchingCocharacters`.

Prescribe two tame enclosing positions whose difference is fixed by the
enclosing transport. Suppose the original normalizer carries the first
to the second in both charts. Choose a rational normalized split chart
for the enclosing group, then origin models over both fields. The split chart
realizes the transport at the source position. Choose torus shifts with the
prescribed values on the full character lattice. By `shifted_integral`, the
shifted image of the first normalizer in the enclosing group is integral.
Use its reduction and the graph just described in `exists_motion_partner`.
This constrains the new point both by the shifted reduction in the enclosing
group and by conjugation of every specified pair in the subgroup. The fibre
is nonempty over the second separable closure by geometric lifting after
removing the shifts. It is Galois stable by the common shifted reduction
comparison and invariance of the cocharacters. The tame parameters give
a fixed point, which descends to a rational point.

The resulting rational point has the same shifted reduction. Integrality gives
motion in the second enclosing chart by `carries_of_shifted_integral`. The
extension hypothesis identifies this motion with motion in the subgroup.
`ReducesMotion.leading_eq` and `ReducesMotion.leading_eq_restrict` compare the
leading terms in the enclosing groups and in the subgroups, respectively.
This proves `tameNormalizerMotion_of_fibre` under the geometric lifting, tame
parameter and extension assumptions.

## Extending the comparison

`normalizerPairedMotion_of_fibre` combines this conditional result with the
reduction to tame representatives. It additionally assumes extension in the
first field and the existence of tame representatives there.
If an enclosing move exists, `pairedMotion_of_move` passes to one tame
pair with fixed difference. The cocharacter comparison gives matching
directions, including after the two inclusions. `MatchesMotion.extend`
then transfers the comparison at this pair to all required positions
with the same partner. If only a smaller move exists, the reduction uses
the identity inclusions of the smaller charts. If neither move exists,
the identity in the second group suffices.

## Supplying the hypotheses

`normalizerPairedMotion_of_integral` inserts the geometric lifting argument
and the coset description of the constrained fibre. The hypotheses left
are pullback of integrality at the origin in both fields, tame parameters
on a coset of the direction kernel in the second field, facet extension
in both fields and tame representatives in the first field.
`normalizerPairedMotion_of_parameters` supplies the two instances of
`originIntegralRestriction` by the bounded powers and character arguments.
The remaining assumptions are the direction kernel parameters,
facet extension in both fields and the initial tame representatives.

More precisely, `originRestriction_of_integral` gives compatibility of
reduction with the inclusions. In the geometric comparison this permits
lifting the prescribed cocharacter transporter inside the smaller group
by `originTransporterLift`. In the descent argument it identifies the
constrained fibre with a coset of the smaller direction kernel by
`motionTameParameters_of_directionKernel` and its coset computation.
Finally `directionKernelParameters` supplies the parameters in the second
field, `facetExtensionStatement` applies over each field, and
`facetTameRepresentative` supplies the initial representatives over the
first field. These are the inputs to `normalizerPairedMotion_of_parameters`
in the final theorem.
