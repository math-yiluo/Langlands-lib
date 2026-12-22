# Recovering the ordered elliptic section

`Chamber.ordered` writes the increasing chamber weights as integers. This
is the exponent of the identity placement with all signs positive, so it
has the signed spectrum of the discrete product. It is the unique nonnegative
exponent with this spectrum and strictly increasing absolute values. Indeed,
`Chamber.range_eq` in `ProductRealSpectrum` recovers the whole range,
including any zero. Two strictly increasing maps on the same finite linear
order with that range agree.

Suppose the orthogonal degree is $2(m+1)$. A strictly decreasing positive
list $l$ of length $m$ gives the list $(l_1,\ldots,l_m,0)$ in the elliptic
coordinates. The permutation `chamberOrder` puts zero first and reverses
the positive entries. The proof of `stableExponent_strictMono` checks the
comparison with the zero index separately from comparisons between two
positive entries.

Let an orthogonal section have standard image the orthogonal factor of
the discrete angular data. By `stable_spectrum_iff` from
`ProductRealTorusStandard` and the preceding uniqueness, the reordered list
equals `ordered` exactly when the orthogonal section has the plane model
`HasRealTorus` for $l$. For an admissible stable section with finite dual
centralizer, `stable_weights` from `ProductRealTorusFactor` now supplies a
unique decreasing positive list. `unique_spectrum` characterizes the list
by the product spectrum alone. `ordered_section` substitutes the equality
of exponents into `elliptic_shifted` and `composed_ofWeights`. Thus the
ordered cocycle gives the actual shifted section and the equality persists
after composition with every elliptic lift.

For any such lift, `factors_iff_unique` characterizes factorization through
a given cocycle by a unique signed exponent representing its cohomology
class with the required spectrum. The existence criterion comes from
`factors_iff_spectrum`. Uniqueness follows by recovering the exponent from
the descended torus character coordinate by coordinate. Specializing to a
weight cocycle gives `factors_ofWeights_iff`, hence factorization for every
signed placement. This assertion concerns conjugacy in the dual group. It
makes no assertion that all placements are related by the real Weyl group.
