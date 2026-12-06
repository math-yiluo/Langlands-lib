# Compact derivatives of the rank-one polynomial model

`compactOrbitCoordinates` takes a chosen row of a unitary matrix
and its conjugate, interpreted as a covector and a column. Under
right translation the covector changes by multiplication on the
right and the column by multiplication by the inverse on the left.

`hasDerivAt_aeval_compactOrbit` differentiates polynomial evaluation
along a tangent curve at the identity, with a fixed left translate.
For a skew-Hermitian tangent, the derivative of the inverse column
action is the negative matrix action. The compact-block formula for
`projectiveLie` agrees with these coordinate derivatives. The
Leibniz rule extends the equality from the coordinates to every
polynomial.
