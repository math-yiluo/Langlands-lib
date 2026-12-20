# The tempered factor in the mixed packet comparison

This module derives a factor comparison from the sign formula of AGIKMS,
Proposition 5.1.2 (pp. 97–98), as used for the co-tempered packet in
Theorem 5.4.1 (pp. 102–103). It uses the infinitesimal sign of §4.1
(pp. 80–81). The assertion here is conditional on the sign formula
`Star` and the assignment `Assigned` of that packet to the table.

Let `X` be an Aubert row at a key \(x\), with tempered original \(z\).
Assume the table presents \(z\), the duality on the group at \(x\) is
surjective on irreducibles, and its signs square to one. `AubertRow.factor`
constructs a `MixedPairing.Factor` between the two table entries. Its
equivalence identifies the groups by uniqueness in the table, then
applies the duality, which is already injective. Its sign is the sign of
that duality, read through the same group identification.

In `Swap.original_arthur`, every good-parity occurrence at the original
has Arthur dimension one, so the Arthur representative is zero.
`AubertRow.pairing_arthur` computes the target pairing there at the
target Arthur representative using `Star`. It is the duality sign on
the original label times \(\beta(x)\). In `transformed`, reindex the
target sum by the occurrence equivalence in `Assigned`. The group
indices agree and the labels become the dual labels. Multiplying the
target connected distribution by \(\beta(x)\) cancels the sign
\(\beta(x)\) in each pairing since \(\beta(x)^2=1\). This gives the
signed transform of the original distribution on every connected test.

`Side.mixedFactor` transports this comparison along the parameter
equalities for two endoscopic sides when the source key is the original
of the target row. `Side.mixedFactor_beta` computes the scalar from the
**untwisted** target multiset. Indeed, the self-dual character of the
side acts on all infinitesimal classes by one permutation commuting with
duality. Mapping the multiset of classes by that permutation preserves
the pair count, by `DualPairs.pairCount_map`.

For a singleton target multiset, `Side.mixedFactor_singleton` assumes a
duality-preserving identification of the classes with irreducible Weil
classes under which the block has the infinitesimal multiset of \(G\).
The source representation is identified, across the given dimension
equality, with `swapRep G`. The sum in `MixedCross.sign` has one term.
Swapping the two special linear factors preserves the infinitesimal
classes, and another application of `pairCount_map` identifies the two
signs. This computes the individual factor only.
