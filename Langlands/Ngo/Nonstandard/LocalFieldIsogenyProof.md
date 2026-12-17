# Local isomorphisms on rational points

`localFieldIsogeny` proves `LocalFieldIsogenyStatement` from
[`ProPIsogeny`](ProPIsogeny.md). Let $F$ be a nonarchimedean local field
with residue characteristic $p$, and let $G,H$ be affine group schemes over
$F$ admitting integral models. Assume the two morphisms $f:G\to H$ and
$g:H\to G$ have composites acting on rational points by the $n$-th power,
with $\gcd(p,n)=1$. Each induced homomorphism restricts to an isomorphism
of a compact open subgroup of its source onto an open subgroup of its target.

The proof applies [`powerInverse`](PowerInverseProof.md) to the homomorphisms
`rationalPoints.map f` and `rationalPoints.map g` with the canonical topologies
`rationalPointTopology F G.X` and `rationalPointTopology F H.X`. Here is how
the integral models and the point topology supply the hypotheses.

* The structure map of an integral model is locally of finite type. Base
  change to $F$ gives this property for the generic fibre. Composing with
  the inverse of the specified generic fibre isomorphism gives it for the
  original group scheme. Thus `rationalPoint_isTopologicalGroup` applies on
  both sides.
* `Langlands.BruhatTits.localField_t2Space` gives Hausdorffness of $F$,
  and `rationalPoint_t2Space` gives Hausdorffness of both point groups. The
  two homomorphisms act by postcomposition on points, so
  `continuous_rationalPointMap` gives continuity for these same topologies.
* For each model, `IntegralModel.localFieldCongruenceOpenSubgroup` at level
  one bundles the first congruence subgroup with its openness in the point
  group. By `IntegralModel.localField_isProP_congruenceSubgroupAt` it is
  pro-$p$ for the actual residue characteristic `ringChar 𝓀[F]`.

The two power identities on points pass directly to `powerInverse`. The
argument requires neither smoothness of the models nor extensions of the
morphisms to the models.
