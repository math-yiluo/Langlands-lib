# Factorization and the relative character at a centralizer element

`Frame.jointComparison` uses the same two blocks in the factorization over
the real Weil group and in the character identity determining a column of
`Frame.supportPairing`.

## The two blocks

Fix a chamber $C$, a move $a$ and a map selecting the planes of one block.
A `SignBlock.TraceModel` packages a block group, its model over the Weil
group, and the two class sums linked to that model by `IsRestrictedTrace`.
For a nonempty block they use the section restricted from the corrected
cocycles of $C.\mathrm{exponent}(\mathrm{unpermuted}(a))$. The two values
use the original and reflected Cartan points. The empty block uses the
Weil group with values one and zero. `TraceModel.nonempty_iff` follows by
packaging the existence equivalence `exists_restrictedTrace_iff` for
ordinary smaller class traces with these ordered weights.

Write $S$ for a presentation of the ambient section in this chamber order,
$y$ for a dual centralizer element and $u=S.E^{-1}(y)$ for the corresponding
plane signs. Choose trace models $T,U$ on their positive and negative blocks.
For each assignment of the signs to the circle coordinates, use a matching
permutation to place the coordinates. Multiply the two original class sums,
add the product of the two reflected sums, and multiply by `assignmentFactor`.
`IsRotationInvariant.jointSum` adds these values over the assignments.

With nonzero ambient denominator, `block_denominators_ne` and
`jointTrace_eq_ratioSum` identify each joint value with
`Chamber.blockValue`. Thus `jointSum_eq` allows any matching permutations
by `Chamber.blockValue_eq`, and `jointSum_eq_determinantSum` removes the
smaller model choices. At a strong rotation `jointSum_eq_quotientSum` then
computes the sum at the image of $y$ under the special occurrence projection,
by `packetProjection_eq` and `quotientSum_apply`.

## Characterization of the coefficients

The ambient hypotheses include connected real points, a compact Cartan with
preconnected subgroup, a positive system, independent frame forms, a Haar
measure on the norm-one subgroup, discrete data matching an orthogonal
section, an oriented exponent, a rotation model with complex chart, the
presentation $S$ and a packet projection in finite occurrence coordinates.
The reference signature is fixed. The two trace models are supplied for the
chosen $y$.

`Presentation.factorization` gives the transporter $S.g$ from the ambient
parameter to the embedded pair of restrictions. It also shows that the
transport of $y$ centralizes the whole embedded fibre product.
`supportPairing_jointSum` evaluates the character with the support pairing
at the projected component. It is the ambient compact Cartan numerator sign
times the joint sum. This follows from `componentCharacter_quotientSum`
and `rotationPairing_eq_supportPairing`.

For an arbitrary complex coefficient function on the oriented classes,
`jointComparison` proves that this character identity for every strong
rotation, compatible invariant and Cartan lift is equivalent to equality
of the coefficients with that column of the support pairing. To prove
necessity, mark each strong Cartan point by the reference chart and use
the trivial invariant. The two weighted characters then agree there, so
`weightedCharacter_strong_iff` gives equality of the coefficients.
Sufficiency is the preceding evaluation. This is a relative comparison on
rotations. It assumes the trace models and gives no Whittaker identification
or comparison of `assignmentFactor` with a normalized transfer factor.
