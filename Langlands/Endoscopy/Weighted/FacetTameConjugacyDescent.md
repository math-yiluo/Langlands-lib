# Descending the torus of a realized chart

`TameConjugacy.exists_torus` constructs a rational maximal torus whose geometric
points have the image `Set.range C.point`. The argument uses the separable
closure $K$ throughout, so it also applies when $F$ has positive characteristic.

Let $a$ be the rational torus inclusion from the pinning and $g$ the point in the
chart. The chart torus inclusion over $K$ is $a_K$ followed by conjugation by
$g$. The map `Lie.affineBaseChangeEquiv_target` identifies its geometric point
image with $g a(T(K))g^{-1}$. For every Galois automorphism $\sigma$,
`WeightImage.exists_realizedBy` supplies a tame operator realizing its action.
The `torus` field of `Chart.Realizes` gives containment of the translated set in
the original set. Applying this also to $\sigma^{-1}$ gives equality. Since $a$
is rational, the translated set is the conjugate by $\sigma(g)$.

The descent calculation follows the conjugated inclusion formula
`radicalGaloisHom_comp_innerIso` from the normalizer cocycle realization
reduction. The source changes by an isomorphism and the conjugating point is
translated. `baseChangeCoeffEquiv` compares the two rational point images over
$K$ with the sets just computed. Each inclusion has smooth source and closed
image. By `exists_factor_of_rationalPoints_of_isSepClosed`, containment on
rational points yields factorization of the group scheme morphisms. Applying
this in both directions proves equality of the subgroup functors.

`Descent.GaloisInvariantClosedSubgroup.overlap_range_eq` now gives the overlap
condition for `IsMaximalTorus.exists_descent_of_overlap_range_eq`. It returns a
rational maximal torus and an isomorphism between its base change and the chart
torus commuting with their inclusions. Evaluating that square on $K$-points in
both directions proves the stated image equality.
