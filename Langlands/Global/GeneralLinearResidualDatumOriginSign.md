# Reduction to the zero parameter

`HasOriginSign` asks for a fixed block transposition to send $v$ to $-v$
at spectral parameter zero on sections of the given shape with a single
common split-trivial cuspidal class. The meaning of the value at zero is
`HasSlotExpansion`, through continuation from a regular chamber.

`HasOriginSign.swapSign` applies to adjacent positions. Choose a Weyl
image of the input by `exists_slotImage`. By `isSlotImage_iff` and
`HasSlotExpansion.permutedSection` it is a section for the tuple in
the new order. The shape is unchanged and the split-triviality and
common-class conditions are preserved. Apply the zero-parameter
hypothesis to this section. On the equality of the two transported
coordinates the adjacent difference is still zero, so
`HasSlotExpansion.adjacent` gives the desired sign there as well.

For a packet evaluation, `HasDatumPacketEvaluation.common` supplies
the common class. Thus `speh_of_origin_sign` follows by
`speh_of_swap_sign` when the real parts of the exponents are antitone.
This is a conditional criterion. It does not establish the sign at zero.
