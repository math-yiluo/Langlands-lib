# Fourier windows under affine block crossings

Assign distinct complex slopes to the two adjacent blocks being exchanged. For
a character and an induced block, the two regularized scalar crossings on the
fixed compact models preserve the required target Fourier window in either
direction. For two induced blocks, the composite of four scalar crossings
preserves both target windows in either order of the two disjoint middle
crossings. These conclusions hold with arbitrary surrounding blocks, each of
which may have its own slope. In every case one neighborhood of the deformation
origin works for all compact-finite vectors.

`characterFirstCrossings` and `inducedPairCrossings` record the crossings as marked character words. Moving an induced block past a character in the opposite direction uses the reversed mixed word. For two induced blocks the reverse is the word with the other middle order on the exchanged pair.

The first and second position characters of an induced block shift by its
common exponent increment because its weight is fixed. Each regularized symbol
satisfies the reflection symmetry and the recurrence of the shifted character
pair near the origin. This gives the crossing records for the landing theorems
of `RealRecurrentCrossingWords`.

The compact equivalences associated to exponent shifts preserve values on the
orthogonal group. The fixed and shifted words have the same list of rotation
positions and mode multipliers, so `FrobeniusWord.eqOn_of_symbols` identifies
their output profiles after the source transfer. Transporting the landed vector
back preserves its profile, and injectivity of compact restriction in the final
expanded principal series identifies it with the output of the fixed word.
