# Haar domination from inverse Jacobians and finite fibers

Let `F` be a proper nontrivially normed ultrametric field and let `μ` be an
additive Haar measure on a finite coordinate space over `F` with its Borel
σ-algebra. Fix an additive Haar measure on `F` and a multiplicative
absolute value whose inverse gives the pushforward factor under scalar
multiplication. Let `f` be a measurable self-map of the coordinate space
and `S` a measurable subset. Suppose `f` has an invertible strict derivative
at each point of `S`, the inverse absolute determinant of that derivative
is bounded above by `c : ℝ≥0∞`, and all fibers of `f` in `S` have
cardinality at most `b : ℕ`. The theorem `finiteFiberJacobianPushforward`
proves that the pushforward of `μ.restrict S` under `f` is dominated by
`c b` times `μ`.

At each point choose a compact open ball on which strict differentiation
gives a continuous injective branch. The local Jacobian formula
`local_map_restrict_eq_inv_det_of_hasStrictFDerivAt` gives its pushforward
on the full ball. On the intersection of the ball with `S`, the branch is
a measurable embedding and its pushforward is bounded by `c` times Haar
measure restricted to the branch image. Second countability gives a
countable open subcover of `S`. The theorem `boundedBranchPushforward`
disjointifies this cover and bounds the sum of branch image measures by
using the fiber cardinality bound.
