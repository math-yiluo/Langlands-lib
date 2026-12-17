# Pointwise intertwining expansions on inverted-root tubes

For a standard parabolic family and a Weyl conjugation from $I$ to $J$,
consider the region where the real root functional exceeds $R$ for each
unipotent root of $I$ inverted by the conjugation. Under the compactness,
closed embedding and automorphy hypotheses of
`intertwiningInvertedRootIntegrability`, the theorem
`StandardParabolicFamily.exists_intertwiningTubeExpansion` gives a single
$R$ with two properties on this region.

* `IntertwiningConverges` holds, meaning absolute convergence of the
  defining integral at every output point.
* The untwisted intertwiner has a pointwise finite expansion in automorphic
  functions for $J$. Its coefficients are meromorphic in coordinates on a
  common domain containing the entire region. This domain condition in
  `HasMeromorphicExpansionOn` allows the expansion to enter the meromorphic
  cocycle identity at each point of the region.

The argument adapts the interpolation and gluing in
`exists_invertedRootCuspidalTestExpansion_on`, retaining the operator
identity before applying a cuspidal test. The general lemma
`hasMeromorphicExpansionOn_of_open` starts with a meromorphic expansion
valid on a nonempty open subset of a connected open region of holomorphy.
It selects an independent subfamily, recovering its coordinates by finite
point evaluations. These evaluations are holomorphic on the larger region,
so the identity theorem extends the reconstruction to that region.
`eqOn_of_meromorphic_of_isPreconnected_inCoordinates` identifies each
recovered coefficient on the overlap with its original meromorphic domain,
and `isMeromorphicOn_piecewise_of_eqOn` glues the two functions.

For the intertwiner, `intertwiningInvertedRootExpansion` supplies the
initial expansion on the fully regular region. Increasing its threshold
to at least that of absolute convergence places it inside the inverted-root
tube. The latter is open and convex in coordinates, and
`differentiableOn_intertwiningOperator_of_integrable` gives the needed
holomorphy there. The selected subfamily retains automorphy.
