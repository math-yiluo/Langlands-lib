# Standard modules of square-integrable Langlands data as blocks

These are the data used in the reduction of the two-block gamma composition to
essentially square-integrable blocks
(`TwoBlockGammaCompositionReductionStatement`): there each block is a Langlands
quotient of the standard module of a square-integrable Langlands datum, and the
composition scalar descends from the standard modules to the blocks.

`standardBlocks` places the standard modules `i(δ_1, …, δ_r)` (`induced`) of a
family of data in the blocks of a given shape.
`exists_surjective_standardBlocks` chooses, for blocks that are the Langlands
quotients of these data, the surjective intertwiners from the standard modules.
They are the blockwise surjections along which the composition scalar of the
two opposite intertwining operators descends.

`standardBlocksRefinementIso` identifies each standard block with the twisted
normalized product of its datum at zero exponents
(`twistedProductInducedZeroIso`). This is the form of the inner blocks
required by the refinement equivalence `refinementSourceEquiv`.
