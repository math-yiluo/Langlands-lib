# Recovering a marking of each fixed point

`markedFrameReverse` proves `MarkedFrameReverseStatement`. Fix the virtual
reference $Z_0$ and the away and crystalline comparisons with the chosen
regular triple. For each point of its specified isogeny class the theorem
produces both an admissible pair of conjugators and a marking of that
point in those coordinates.

## A common integral frame

First work with an arbitrary fixed tuple $t$ of the Hecke correspondence.
The private lemma `MarkedFrame.sourceFrames_nonempty` uses
`fixedPointDieudonne v` and the embedding of the test field given by the
crystalline comparison. It takes the integral frame
$B$ given by `CrystalPeriod.markingTupleFrame` for $t$ at this embedding.
The period identity `traitCMTriple_period` identifies the extension degree
with the period of the tuple. It supplies the index equality in
`traitCrystalScale`, a unit in the Witt fraction field.

Two properties of **this same frame** are needed. The identity
`markingTupleFrame_pairing` evaluates the polarization through the Weil
duality of the tuple as the image of the Harris form multiplied by that
unit. Applying `markingPosition` to $B$ gives a binary position of its
point after the twist specified by `markingShift`. At every embedding the
count equals the prescribed Hodge multiplicity. Together these data give
an element of `MarkedFrame.sourceFrames`.

## The point and its two coordinates

Apply the lemma to `IntegralRepresentation.traitVirtualTuple` at the given
point. `MarkedFrame.exists_of_sourceFrames` uses membership in the isogeny
class to choose one polarized rational isogeny to $Z_0$. Its away coordinate
recovers the source level orbit. The crystalline coordinate gives the
integral lattice test, with the shifted position putting the conjugator in
the required test support. The two coordinates therefore give a marking
of the original point for the specified comparisons.
