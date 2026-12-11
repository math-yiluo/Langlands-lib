# The central projector on local regular character representatives

`FullSliceCharacterTest` records a smooth compact test that agrees with a
transported slice character in a regular neighborhood.
`exists_fullSliceCharacterTest` assumes inner type, a full zero group, and a
zero split Lie component. Given a regular character function of an irreducible
unitary representation for the slice Haar measure, Haar transport identifies
the group and slice integrated actions. Inner type gives the Harish-Chandra
class condition and makes the chosen regular point Harish-Chandra regular.
`HarishChandraRegularHaarDensity` supplies a smooth local density for the
trace, and localization and uniqueness of continuous representatives give the
test.

`TensoringCharacterProjector.exists_localCharacterTest` assumes a connected
group with full zero group and zero split Lie component, a supplied central
projector onto the image Harish-Chandra module, and regular character functions
of the irreducible unitary input and of the image for a common Haar measure.
Multiplying the input test by the smooth trace of the finite-dimensional
factor gives a local test for the tensor character. The regular tensor
character is conjugation invariant, so this test has the same local invariance.
`TensoringCharacterProjector.fullSliceCharacter_pairing_eq` then identifies
the pairing of the left central derivative with the tensoring image character.
The bilinear central transposition and uniqueness of continuous representatives
show that the right derivative of the local test by the transported projector
element gives the image character at the regular point.
