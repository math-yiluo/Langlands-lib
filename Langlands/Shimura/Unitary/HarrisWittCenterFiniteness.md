# Finite character fibres of the Harris parabolic centre

The map `harrisMatrixCoordinateLie` evaluates the Harris Lie algebra
at a matrix place. It is surjective, since a matrix can be placed in
one coordinate with zeros elsewhere. Composing with the natural
matrix action surjects onto the endomorphism algebra of the column
space.

Lie's theorem gives a nonzero common eigenspace for the solvable
radical on this column space. The ideal weight-space theorem makes
it stable under the full Lie algebra. By surjectivity, it is stable
under every endomorphism, and therefore equals the whole column
space. Each radical element acts by a scalar at each matrix place.
The similitude coordinate has zero bracket, so the radical is
central. The general inclusion of the centre in the radical gives
equality.

The finite parabolic projection theorem applies to this reductive
Lie algebra and the integral split grading. It makes the enveloping
centre of the split centralizer finite over the Harris enveloping
centre. Consequently `harrisWittCenterProjection_finite_characterFibre`
proves finiteness of the set of scalar characters extending prescribed
values through the projection.
