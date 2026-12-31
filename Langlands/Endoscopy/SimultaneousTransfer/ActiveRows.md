# Nonzero individual orbital integrals on matching rows

For local matching data $A$ and a source test $f$, `A.activeRows f` consists
of the strong auxiliary rows $d$ admitting at least one matching rational
regular source point $p$ at which the normalized connected-centralizer
orbital integral of $f$ is nonzero. The matching sum can still vanish by
cancellation. Conversely, `active_of_ne` follows from `row_zero` by
contraposition.

In characteristic zero, `isOpen_activeRows` proves that this set is open in
the space of strong rows. This is a support lemma for the restriction of
the transfer equations of Mœglin–Waldspurger, I.4.11(i), pp. 95–96.
It does not require any variation hypothesis for transfer factors.

## Proof

The identity `Source.inv_index_mul_normalized` expresses the full-centralizer
integral as the connected-centralizer integral divided by the component
index. The quotient is finite and contains the identity coset, so the index
is positive. Thus `SourceSpace.fullIntegral_ne` identifies their nonzero sets.

Fix a matching pair and its norm lift. On a continuous family in the domain
of the lift, `NormLift.sectionTrack` uses the common conjugators from the
lift and the regular slice properness theorem. The latter applies because
all section points are in the same centralizer slice. On a compact Hausdorff
parameter space the resulting full orbital integral is locally constant
by `FullTrack.constant`, with a common measure and locally constant absolute
discriminant. Testing openness on maps from compact Hausdorff spaces proves
`NormLift.locallyConstant_fullIntegral` on the domain itself.

Start from a witness with nonzero integral. On all sufficiently close rows
in the target slice the section gives matching source points and the full
integral retains its nonzero value. The zero-set identity recovers nonvanishing
for the connected integral. Geometric conjugacy of auxiliary rows preserves
the source locus, so `near_of_slice` gives the assertion on a neighborhood
in the whole row space.
