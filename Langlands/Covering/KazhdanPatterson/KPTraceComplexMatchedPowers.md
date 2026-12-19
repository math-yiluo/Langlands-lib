# Matched powers over totally complex number fields

`KPTraceCoverData.exists_complexMatchedPowers` proves the conclusion of
`KPTraceArchPowersStatement` under `NumberField.IsTotallyComplex K`. The
rank is $r+1$, and the construction also works at $r=0$. The degree is any
positive $n$ with the specified roots of unity. Both families of Haar
measures on the local centres are prescribed.

The source character is trivial on positive real ideles by
`centralIdeleCharacter_positive_of_splitCentre`, using the split-centre
condition in `KPLinearIndex`. `PlaceCharacters.restrictions` then identifies
the given linear characters with `kpTraceLinearRestriction` by evaluating on
scalars, using `kpTrace_linear_restriction`. For the covering characters,
`RestrictedProductCocycleData.kpTrace_single_val` identifies the embedding
in the given restriction with the local embedding in `kpTraceCoverRestriction`.

Choose the radii using `exists_detecting_radialSquares` and take
`archLinearKernel` at every index. The nonzero initial action and the scaled
linear power identity follow from `DetectsKPSourceByRadialSquares.linearPowers`.
Use `HasArchPowerFactors.extend` with zero finite factors. The infinite linear
factors give `RealizesKPSourceKernel` and satisfy the smoothness condition.

For the prescribed linear centre measures $m$, `exists_archCentreMeasures`
gives covering centre measures $q$ compatible with $m$ at infinity. For each
place $w$, Haar uniqueness gives a positive $d_w$ such that
$q_w=d_w p_w$ for the prescribed covering centre measure $p_w$.
`rescaleCoverTest` is the internal operation of multiplying the covering
factor at $w$ by $d_w$. The same $d_w$ works at every power index, and the
average of the new factor with $p_w$ is exactly the average of the original
one with $q_w$ by `exists_central_rescaling` in `KPTraceTensorMatch`.
Thus `HasArchPowerFactors.averagedMatch` supplies the orbital identity with
the prescribed measures and characters.

`complexCoverPowers` gives the product Haar measure, scaled convolution powers
and smoothing for the rescaled factors. The remaining local conditions are
checked at each odd index. Support, continuity and the kernel character are
preserved by `LocalTest.rescaleCover`. The two inputs of the local convolution
can be retained by dividing the nonzero convolution coefficient by $d_w$,
as in `rescaleCoverTest_convolution`.
