# Character independence of normalized root operators

`RootSpectrum.transfer` takes a simultaneous normalization for the standard
character at coordinate scale \(s\) and uses precisely its families for
the original character at scale \(rs\). The source representation is
irreducible and unitary and both scales are nonzero. The comparison requires
`RayVolumes r`, the match between the volume ratios of the graded data and
the real root multiplicities. In particular the construction preserves
the regular domains and, by `transfer_smooth`, smooth holomorphy.

For the proof, `NormalizedBy.rescale` treats any continuation under
multiplication of its measure by a positive real number. The values of
the rescaled continuation are multiplied by that number, by
`Continuation.rescale_value`. A multiplier whose product with this number
is the old multiplier therefore gives the same normalized family on the
common regular set.

Apply this to the factor \(r^n\) for a ratio chart of real dimension \(n\).
`RootBases.rootVolume_mul` computes the measure change, and
`RootSpectrum.scalar_standard` gives exactly the required scalar equality.
`RatioIntegral.normalizes_of_integral` compares the rescaled continuation
to the one used to define the new integral via uniqueness. This proves
`normalizes_of_standard` pair by pair.

`eq_standard` also compares independently chosen normalizations. They
agree as meromorphic families after the transfer, and `Agrees.specialize`
gives equality of smooth operators at every common regular point.
The argument establishes this comparison given the normalizations and
volume match, independently of how the wall tests were proved.
