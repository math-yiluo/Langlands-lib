# Absolute directions with a change of regular element

`RootModel.absoluteRay` associates to a lattice vector the normalized root
chosen from its restriction to the split center. `RootModel.rayAt` transports
this direction to the source of a Weyl lift and normalizes it there.

For a standard Levi with full split center in a classical matrix root model,
`absoluteRoot` gives an actual root for each signed absolute line. Its value
on an integral diagonal cocharacter is a positive multiple of the ordinary
dot product with the line. With `SplitShape` and `EvenEntries`, the maps
`absoluteRay` and `rayAt` give bijections from the union of the positive and
negative absolute lines to the respective sets of root directions.

These statements derive from separation of positive directions in
`ArchimedeanSplitDirections` and coverage in `ArchimedeanDirectionCoverage`.
Fullness makes restriction injective, so a positive line has nonzero weight.
Evaluation on the regular element separates the signs. Negation therefore
extends injectivity and coverage to both signs. The inverse split equivalence
recovers a direction after transport by `mapDirection_inverse`, even when the
regular elements used to normalize the two sets of rays differ.
