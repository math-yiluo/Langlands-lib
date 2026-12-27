# Integral heights of the full place products

`InvariantCut.IntegralRow` asserts that the heights of the measured
block of a fixed Levi row lift to integral cocharacters of that row.
`PeelBlocks.IntegralProducts` collects this property for the original
whole block and the induced whole block for each admitted node over
each Levi. Each induced block uses its own based datum, action and
real frame.

`RootInduction.LocalData.LocalFactor.integralProducts` gives these
properties for a list of decomposed places together with the normalized
retained families. The proof combines the lift for individual place
heights from `IntegralChamberHeights` with the product construction in
`DecomposedProduct`.

The point block has only zero heights. For an auxiliary place the
representation equalities identify its measured blocks with the
degree-scaled global place blocks. Applying the lift in the corresponding
invariant frame gives integral coordinates for the original row, every
induced row and the proper Levi models. Adding the lifts under products
and inducting on lists handles all auxiliary factors, including the
empty list.

Finally the retained factor has integral local chamber heights. On the
original row use the image parameter and the prescribed character.
For a node over the top Levi use the retained induced family, and for
a proper Levi use the family in its lower model. In each case the
whole product adds this local lift to the auxiliary lift in the same
cocharacter lattice.
