# The scalar cover of the Harris signature product

The scalar cover at one place multiplies a scalar circle matrix by a
determinant-one matrix. Taking the product of those covers and using
`harrisSignatureProductEquiv` gives `harrisSignatureCentralCover` from the
product of the scalar circles and `HarrisDetOneProduct` to
`HarrisUnitaryGroup n I d`, the product over the places of the signature
unitary groups. This is the multiplier-one subgroup of the real similitude
group, written in signature coordinates. Reordering the coordinates is a
homeomorphism. The cover is proper because each place cover is proper. In
positive dimension `0 < n` it is an open quotient map, because each place
cover is one. In positive dimension properness and surjectivity give the
Haar pushforward theorem `isHaarMeasure_map_harrisSignatureCentralCover`.

The kernel criterion `mem_harrisSignatureCentralCover_ker_iff` holds in every
dimension. It applies `mem_signatureUnitaryCentralCover_ker_iff` at each
place: a pair lies in the kernel exactly when each circle coordinate is an
\(n\)th root of unity and the determinant-one tuple is the inverse of the
corresponding scalar tuple.

The descent theorem `existsUnique_harrisSignatureCentralCover_action_iff`
assumes positive dimension `0 < n`. Under that assumption a commuting pair of
monoid-valued actions on the scalar and determinant-one products descends
uniquely to the Harris unitary group exactly when the two actions agree on
each scalar-root tuple. The proof uses the quotient group by the cover kernel
and the surjectivity of the cover in positive dimension. It applies to every
monoid of values, including the bounded linear operators on a space.
