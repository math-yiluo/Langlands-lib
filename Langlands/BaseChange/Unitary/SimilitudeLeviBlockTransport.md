# Block transport for regular centralizers

`HasLeviBlocks` records that an ambient similitude is the inclusion of an element of a specified standard Levi with a prescribed tuple of matrix blocks. The matrix identity with `ambientOfBlocks` suffices to establish this predicate by the Levi membership criterion and injectivity of the block embedding.

For a regular semisimple element $x$, two ambient frames $a,b$ with the same image of its matrix act identically by conjugation on the matrix commutant. Indeed $b^{-1}a$ commutes with the matrix, so it commutes with every member of that commutant by `commute_of_commute_regular`. This proves `conj_eq_on_regular`. In particular a tuple of block conjugators gives an ambient frame whose effect on the commutant agrees with that of any prescribed frame.

`centralizerConj_hasLeviBlocks` applies this observation to ordinary transport, giving the conjugation formula on every block of a centralizer element represented in the Levi. `twistedCentralizerConj_hasLeviBlocks` applies it to the regular scalar extension and the ordered norm. In this case the block formula first extends the entries and then conjugates. The block descriptions of both matrices come from `SimilitudeLeviProductNorm`.
