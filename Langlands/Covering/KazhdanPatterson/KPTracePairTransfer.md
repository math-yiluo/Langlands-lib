# Comparing the two descended orbital integrals

For a real spin cover, `radicalLift` is the continuous lift of the inclusion of the unipotent radical that sends the identity to the identity. Radical coordinates identify its domain with a real vector space. Uniqueness of lifts on this connected space gives `realSignedSquare_pair` by comparing projections and values at the identity.

`realPairLinear` uses `realPairTransform` with exponent one and evaluates the linear test on the block element times a radical element. `realPairSquare` uses exponent two and evaluates the cover test on the signed square of the block element times the lifted radical element. These are the two displacement factorizations needed for parabolic integration.

For an Abel pair and a block element $d$ with both $d$ and $d^2$ regular semisimple, `matchAt_pair_iff` identifies `RealSpinMatchAt` with an equality of weighted orbital integrals on the last block. Properness of the orbit and of its square controls the supports needed for `integral_realPairAverage`. The two applications of this formula have a common positive measure factor. Cancelling it and applying the displacement formula gives the equivalence, with the zero measure case handled separately.
