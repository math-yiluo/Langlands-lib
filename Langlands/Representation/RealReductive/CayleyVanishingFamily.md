# Selecting a relative coroot family by vanishing

Let $T$ be a `SeriesCartan` for the inducing representation of a zero Levi.
For any set $U$ of split vectors, `testVectors` consists of the compact
series vector $X$ and the images of $U$ in the Cartan. Assume that all roots
vanishing there are real with even mutual pairings, in the sense of
`HasEvenRealPairingsOn`.

The construction `vanishingFamily` selects all the vanishing roots with
positive value on the regular element of the parabolic pair. Every real
root restricts to a split root by `isRoot_splitRestriction`, so regularity
chooses exactly one root of each opposite pair. This gives
`vanishingRoot_or_neg`. Finiteness gives a numbering, possibly empty.
The result `HasEvenRealPairingsOn.stronglyOrthogonal` applies to distinct
entries, since positivity excludes opposite pairs.

To apply `SeriesCartan.relativeFamily`, consider a root in the negative
coroot count of a selected triple which vanishes on the common split
kernel. Every element of $U$ lies in that kernel. If the root also vanished
on $X$, it would violate the even pairing assumption. This proves the
required negative tests, so the relative family covers the singular roots
for that kernel.

For an imaginary exponent $\nu$, the invariant trace form represents its
imaginary part by the split vector `imaginaryTraceDual`. The result
`traceForm_coroot_eq_zero_iff` identifies vanishing of the exponent on a
real coroot with vanishing of the root at that vector. Hence inclusion of
the vector in $U$ implies the parameter condition on the selected family
by `vanishingFamily_parameter`. This construction leaves the choice of
$U$ with the required pairing property open.
