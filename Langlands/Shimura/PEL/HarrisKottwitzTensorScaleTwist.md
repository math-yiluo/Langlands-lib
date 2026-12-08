# The inverse scale character on automorphic tensor factors

Fix a connected reductive rational Harris similitude group attached to a
division algebra, a joint automorphic forms realization of a canonical Hilbert
summand with its archimedean and finite tensor factors, and a continuous
character \(\chi\) of the real centre.
`AutomorphicTensorFactors.inverseScaleTensor` composes the tensor realization
of the summand's finite vectors with multiplication by the inverse adelic
scale character. The resulting forms transform by \(\chi^{-1}\) on the positive
real scalars. The division hypothesis identifies these scalars with the real
image of the canonical split centre, and continuity of \(\chi\) gives the
smoothness of the multiplying character. The range is the full inverse-scale
realization of the finite vectors because the tensor realization is a linear
equivalence.

The compact action is multiplied by the character of the positive scalar
coordinate of the stabilizer. The Lie operator gains the differential of this
character on the split centre, times the identity. The finite action is twisted
by the inverse finite scale character. The intertwining identities follow from
the translation and differentiation formulas for multiplication by the scale
character in `HarrisKottwitzAutomorphicScaleTwist` and the three intertwining
identities of `AutomorphicTensorFactors`. For the Lie action the proof uses the
exponential expression of the scalar character.
