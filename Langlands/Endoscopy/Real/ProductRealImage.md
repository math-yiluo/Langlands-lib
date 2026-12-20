# The real standard image and odd dilations

For weights satisfying `Kind.Weight`, `standardImage_realSum` constructs
the two standard factors of `realSum` with marking character
`realMark s.eta`. It assumes `Parameter.DirectSumLStatement` at the
universe of the real Weil group. This supplies local Langlands
representations on the sums, including the required regularity.

`realSides` splits the row representatives of `ProductRealForms` using
`Blocks.exists_assembled` and recombines them by `presents_of_assembled`.
The left representation preserves an alternating form and has trivial
determinant, since each row does. The right representation preserves a
symmetric form. `Presents.det` and `sumDet_realSum` compute its determinant
as the prescribed character. This already proves the standard test in
even right dimension.

In odd right dimension `realOddTwist` twists the right representation
by that character. `Parameter.parityCharacterTwist` preserves its parity
because the datum is untwisted and the character is quadratic. In dimension
$2n+1$ the new determinant is $\eta^{2n+1}\eta=1$. The character in the
standard embedding cancels the twist pointwise, leaving the same
presentation of the original formal sum.

## Comparison with the marked datum

`RealData.AcceptsStandard` asks that the standard test imply membership
in the supplied real image on sums of distinct rows satisfying the weight
and discrete series conditions. This comparison is a separate hypothesis.
Under it and the direct-sum hypothesis, `Problem.image_of_odd` starts
with the discrete realization of the base weights, preserves distinctness
by the injective dilation from `ProductRealScale`, and applies the real
standard test at every odd scale. Thus `Problem.occurs_iff_centre` reduces
occurrence to oddness and the required central character.
`Problem.common_of_centre` applies the common-scale criterion of
`ProductRealScale` when that central character holds at all sufficiently
large odd scales. Its conclusion uses the two test systems corrected at
scale one.
