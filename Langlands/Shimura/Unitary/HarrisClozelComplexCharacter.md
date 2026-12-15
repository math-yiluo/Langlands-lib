# From global to local infinitesimal characters

For a totally complex number field and a complex place $v$, `complexPlaceWeight` lists the two weights in the order of the chosen embedding and its conjugate. Suppose the global operator realization has the infinitesimal character attached to the indicated highest weight. Then `complexPlaceWeight_block` identifies the scalar action of the enveloping center of either matrix factor on the global space.

If the ordered pair is $(-w_0a,a)$ with $a$ strictly decreasing and the compact-finite vectors of a complex group representation embed equivariantly for the complexified Lie algebra into the global space at $v$, `complexPlaceWeight_infinitesimalCharacter` gives the infinitesimal character of this pair on the local representation.

## Origin and argument

The identification of the embedding center with the block inclusion follows the calculation in `ComplexPlaceCentralAction`. It compares the algebra maps on generators. The scalar identity then follows by `isHighestWeightCharacter_block` and the global central action. The embedding intertwines the lifted enveloping actions, so injectivity gives the same block characters locally. The finite-dimensional witness from `exists_highestWeight_witness` and the criterion `hasInfinitesimalCharacterOfWeight_of_block` give the character on the entire center.
