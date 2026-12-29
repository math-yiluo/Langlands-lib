# Pinned multipliers along a signed weight path

For a relative grading \(D\) and a family of wall blocks \(B\),
`signedPinned` evaluates the reciprocal of `inverseArthur` at the
additive shift of a weight. It uses \(B_\beta\) on the initial
positive set and the dual of \(B_{-\beta}\) on its negative. This is
the sign convention in `RootSpectrum.ofPositive`. It matters on the
second step of a path, whose inversion set can contain weights negative
at the source.

Suppose that on the signed support the shift equals the degree times
the analytic parameter on the corresponding axis. `pinned_group` then
computes the pinned spectrum of each ray by multiplying `signedPinned`
over the fibre. On a positive ray this follows by applying
`Path.Rays.spectrum_pinned` and substituting the shift. On a negative
ray the proof negates the weights in the fibre, dualizes the blocks
and negates the axis. Additivity of the shift supplies the same sign
change. Disjointness of the initial positive and negative sets selects
the dual branch of every resulting weight factor.

`direction_product` separates the constants from these products for any
two compact labels in the same arrangement. For a realized weight path
and folded path between three standard classical Levis with relative
signed permutations, `pinned_products` combines this with
`RelativeGrading.constants_products` and the three fibre product
identities in `ArchimedeanPathRays`. For each step and for the direct
path the result is the product of inverse lambda factors over the
folded inversion set times the signed factors over the weight inversion
set. The second step evaluates at the parameter transported to its
own source. These are finite scalar identities, with no assumption
of length additivity.
