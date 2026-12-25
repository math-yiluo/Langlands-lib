# Proof of the localized label counts

`blockModels` proves `BlockModelsStatement`. That statement is an
implication whose hypotheses are `SelectionTestStatement` and
`EvenOrbitStatement`. The proof applies these hypotheses and uses no proof
of either of them.

The proof first uses a general counting lemma. Given the character
criterion and the cardinality of the copy type, choose an equivalence
of this type with `Fin m`. Map an index above a label to the new copy
index and its underlying occurrence. The criterion converts its character
proof in both directions. The inverse preserves the label and recovers the
copy via the inverse equivalence.

For `BlockPacket.model`, evaluation of the product pairing shows that it
is the localization pairing composed with the specified global map. This
makes the full test the first row criterion in the hypothesis
`SelectionTestStatement`. The symplectic case uses `selectedSp_full` at
nonzero central determinant. The even case uses the second row criterion
and the hypothesis `EvenOrbitStatement` to compute the size of the copy
type. The two product formulas follow from `Localization.pairing_sp` and
`Localization.pairing_even`.

For unitary data apply the full criterion and `Unitary.Datum.seed_swap`.
The split fibre condition makes the local good index type empty. The
local character is therefore trivial by `Unitary.Datum.empty_character`,
so the place is outside the support of the local pairings.
