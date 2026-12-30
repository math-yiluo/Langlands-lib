# Normalized central averaging and the full source trace

Arthur, *A stable trace formula III*, §5, Lemma 5.1(a), pp. 63–69,
uses spectral transforms with prescribed central character. This module
derives a change of test space for the image condition used in that
argument. It works on an ordinary nonarchimedean source.

Let \(Z\) and \(\zeta\) be the chosen central subgroup and character,
\(D\) the ordinary valuation chart and \(Z_0\) the kernel on \(Z\) of
its linear height. The compactness condition on the source centre makes
\(Z\) closed, since the twisted linear height is locally constant and
its fibres intersect \(Z\) in compact sets. The rational centre comparison
makes \(Z\) central in the group of rational points. The ordinary central
valuation fibres are then compact. In particular \(Z_0\) has finite
positive volume for any Haar measure \(dz\) of \(Z\).

`normalizedSourceAverage` takes a compact Schwartz–Bruhat test to a test
compact modulo the centre by the formula
\[
 A f(x)=\frac{1}{\operatorname{vol}_{dz}(Z_0)}
        \int_Z \zeta(z) f(zx)\,dz.
\]
Let \(U\) be a distribution satisfying \(U(L_z f)=\zeta(z)U(f)\),
where \(L_z f(x)=f(z^{-1}x)\). Then `fullSourceRow_average` gives
\(\operatorname{fullSourceRow}(U)(Af)=U(f)\). For a test cut at a
single height, `distribution_centralAverage_cut` shows that only the
class of that height contributes to the sum of representative slices.
Its volume factor cancels the normalization. A compact test is a finite
sum of such cuts by local constancy of the height.

`fullSourceRow_realize_iff` applies this identity to all distributions
in a transform and all prescribed vanishing conditions at once. In the
other direction the sum of the representative slices is a compact test.
`sourceCharacterSpan_translate` obtains the translation law for virtual
characters by linearity from the admissible character formula. Thus
`sourcePaleyWiener_iff_compact` reduces the invariant image description
for these families to the corresponding description on compact tests.
The image description itself remains a hypothesis in applications.
