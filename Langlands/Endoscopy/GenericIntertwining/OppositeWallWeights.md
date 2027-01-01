# Opposite weights on a separating Levi

Write $N(H)$ for `nilradicalWeights A L H`. The condition `OrientedWeights`
says that each nonzero restricted coroot $\beta$ has exactly one of
$\beta,-\beta$ in $N(H)$. It isolates the sign rule used in
`SignedChamber.complement`. A signed chamber in a faithful frame satisfies
it. There is also a criterion `OrientedWeights.of_cocharacter` for a
central cocharacter $y$ nonnegative on $H$. It requires that every coroot
orthogonal to $y$ restrict to zero and that every coroot positive on $H$
pair strictly positively with $y$. Indeed, if $\beta$ is absent, a coroot
lifting it must pair negatively with $y$. Negating the lift gives a
witness for $-\beta$. The strict positivity assumption precludes both
signs occurring together.

## The single separating Levi

Each nilradical weight is a restricted coroot and is nonzero by evaluation
at a cocharacter witnessing positivity. Thus for two oriented chambers
$P,Q$, negation exchanges $N(P)\setminus N(Q)$ with $N(Q)\setminus N(P)$.
If the separating set is $\{T\}$, `WeightPartition.mem_iff` identifies the
first difference with `leviWeights A L T (P.P ⊓ T)`. The separating set is
unchanged upon reversal. Applying the identification twice proves
`WeightPartition.oppositeWallWeights`, which supplies the wall identity in
`ReflectedBlockPairs.adjacentLineTests` given a weight partition and
orientation throughout the parabolic set.

## Reflection for any pair of chambers

For oriented endpoints in the parabolic set, `ReflectedBlockPairs.norm_reflected`
proves the following equality under `WeightPartition` and `ReflectedBlockPairs`
for the frame normalizing factor.

$$
  \lVert r_{P\mid Q}(-\overline{s})\rVert
    =\lVert r_{Q\mid P}(s)\rVert .
$$

The internal argument expands the two products with
`normalizingFactor_frameWeightData` and reindexes by negation. The exponent
at $(-\beta,-\overline{s})$ is the conjugate of the one at $(\beta,s)$
because the weight evaluations are integers. `ReflectedPair.norm_rankOneFactor`
gives equality of the corresponding norms. This compares the pointwise
scalars, using Lean's total division throughout. It makes no assertion
that the scalars are invertible or that an intertwining integral converges.
