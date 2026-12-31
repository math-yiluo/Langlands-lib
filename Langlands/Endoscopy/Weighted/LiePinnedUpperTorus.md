# Pinning the upper Lie stabilizer

The torus used by a Lie orbit factor comes with two kinds of coordinates. `LiePinnedSplitting` gives an identification of its cocharacters over a splitting field and specifies the characters of the conjugated stabilizer points. `ShiftedClass.UpperTorus` gives the actual map `u` into the group. The comparison here is derived from those definitions for the torus square in twisted descent.

`LiePinnedSplitting.upperCoord` extends the cocharacter identification to the geometric field. If the two descriptions use the same stabilizer equivalence, `upper_square` identifies the composite of `upperCoord y`, the base change of `u`, and conjugation by the splitting element with the pinned inclusion of `y`. This is an equality of group scheme maps out of the multiplicative group over the algebraic closure.

For a unit `z`, the tensor formula for evaluation of a cocharacter and the chart formula give the value of each character of the conjugated point. It is `z` raised to the pairing with `y`. Characters separate points of the split torus, giving equality on units. The compatibility of the affine and rational base change comparisons then gives equality on rational points over the algebraic closure. Density applies because the multiplicative group is smooth and hence reduced over the field, and the target is affine over it.
