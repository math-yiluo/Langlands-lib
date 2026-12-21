# The untwisted identity on the two parabolic models

`consumer` proves `ConsumerStatement` from `EqualExponentStatement` and
`CoTemperedRowsStatement`. The comparisons of the two factors with the
block model are hypotheses. They concern the normalized map and the
induced extension separately.

Given `Compares`, choose the normalized map whose existence is part of
`BlockIdentity`. For a source section $f$, the two comparison equations
send the image of $f$ under the parabolic self-map to
$I(e) R(\mathrm{src}(f))$. By the block identity this is
$\mathrm{src}(f)$. Injectivity of the source identification gives equality
on sections, hence equality of intertwining maps.

For a sorted piece, the identification of the permuted family in
`LeviNormalized` and the block equivalence at $\sigma j$ give the required
rank isomorphism from block $j$ to block $\sigma j$. Both parameter
conditions hold for a constant shift. The equal-exponent identity therefore
gives the self-map equality for each piece. `sortedStages` supplies this
family of equalities to `SortedModel.Decomposition.stages`.

For a merged induction apply the row theorem to the permutation in
outside-first order and the specified descending equivalence. The
comparison gives the self-map equality for each permutation. The
identification of the underlying linear map with the presentation operator
then gives `CoTempered.Presentation.Permutations.Normalized`.
