# Fixing the discrete occurrence

`initialFixed` proves [InitialFixedStatement](InitialFixed.md), the
fixed-label part of AGIKMS, Lemma 7.2.2(2), p. 123. Fix a tempered
occurrence $σ$ satisfying `InitialDiscrete` and take its
`InitialFixed.Inputs`.

The private lemma `no_twist` first excludes every maximal twist using the
supplied Jacquet tests. A putative occurrence of exponent $x$ gives a
positive integer $2x$, hence a block of length $d=2x+1\ge 2$. Membership
and the discrete multiplicity bound force its multiplicity to be exactly
one. Vanishing of the top derivative therefore says that the first Jacquet
operator is zero on the coded label, contrary to detection of the
occurrence.

The proof then splits along the definition of `PacketTable.Operators.models`.

On the connected branch (`connected`), `First` together with the exclusion
of every maximal twist implies cuspidality of the pullback. Its actual
cuspidal series index is the full simple root set. The canonical rational
cuspidal eigenvalue gives exactly the class equality, including the sign
of the full set, required by `atGroup_dual_iff` with the same
representation on both sides.

For a full group (`component`) a subsingleton label type settles the claim
directly. Otherwise use `ComponentAssignment.equiv_iff_outer` with the
given nonzero map on the identity component. The trace formula and the raw
outer test identify the two characters on outer tests up to the support
sign. If the rank is even this suffices. If restriction is reducible,
`twistOfReducible` identifies the original representation with its
quotient-character twist. The character on an outer test is then its own
negative and vanishes. The trace computation gives vanishing there for the
assigned representation as well. The resulting equivalence identifies the
irreducible classes.

Finally `JacquetHead.Action` transports both conclusions to the
permutation.
