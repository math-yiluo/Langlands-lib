# Linear Hecke words and the split integral

`kpTraceLinearInsert` acts on a family of linear test functions by the successive local convolutions `kpTraceInsertWordAt`. A letter specifies a finite place outside a prescribed set, a standard spherical generator and whether to use its adjoint. The local matrix argument is transported by `kpTraceLinearCoordinate`, and each letter uses its spherical Haar measure. The rightmost letter acts first.

For a tensor with continuous compactly supported product and factors equal to one on the prescribed levels almost everywhere in the cofinite sense, `kpTraceLinearInsert.integral` identifies the integral after insertion with `kpTraceAmbientWord` applied to the original integral. Both use the same normalized split integral, central cutoff, character and Haar measure on the determinant norm one group.

The proof uses `kpTraceInsertWordAt.linear` to express the new tensor as an average of adelic translates. `kpTraceLinearCoordinate.single` identifies the translating elements with the finite insertions, whose actions agree after normalization by `kpTraceLinearAction.split`. The letter integral is then `kpTraceAmbientLetter.apply`. The word identity follows from `kpTraceInsertWord.integral` applied to the isometric action on the entire automorphic space.
