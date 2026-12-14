# Nonvanishing far along a split ray

For the regular place in Flicker and Kazhdan, *Metaplectic correspondence* (1986), §§15 and 19–20, one needs a nonzero contribution from a covered local target. This local result uses the character lifting relation of §3. It proves nonvanishing at arbitrarily large powers of a split diagonal on the star side when the ordinary component is spherical. It allows a change of local field model between the ordinary component and the cover.

## Ordinary chamber traces

`frequently_kpSphericalChamberTrace_ne_zero` considers the chamber expression in `KPSphericalJacquetCharacter`. The spherical Borel Jacquet quotient is nonzero and the integral torus fixes the whole quotient. At weight zero the trace identity for the lattice action therefore gives a nonempty multiset of weights. On multiples of a direction the weight sum is the power sum of a fixed nonempty multiset of complex units. If these power sums vanished beyond a threshold, raising all roots to the threshold power would give a multiset with all positive power sums zero. The interpolation identity `kp_card_eq_of_power_traces` applied with the empty multiset rules this out. The half-modulus factor never vanishes.

## Transfer to the cover

`HasKPFrequentStarValues` means that for arbitrarily large natural numbers $j$, the star image of the $j$th power admits a nonzero covered character value.

`IsKPCharacterLift.frequently_star_ne_zero` assumes the Hilbert pairing and diagonal cocycle identities and an equivalence of the ordinary model with a spherical automorphic object after transport by a bicontinuous field isomorphism. Use a diagonal whose entries have strictly decreasing orders in that field model. At positive powers the diagonal remains regular after taking the covering degree power. Every diagonal in the corresponding power fibre has the same orders. Consequently `kp_spherical_character` gives one common ordinary value on this fibre.

The split fibre identity `kpSplit_finsum_star` removes the star ratios from the root sum. As in `KPSphericalLiftUniqueness`, the resulting sum is the ordinary value multiplied by the positive total discriminant weight. The lifting constant is nonzero. Thus each nonzero chamber trace on this ray forces a nonzero covered character value at the star lift. The conclusion concerns arbitrarily large exponents and allows vanishing at other exponents.
