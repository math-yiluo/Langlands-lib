# Restricting the universe of a Chevalley representation

`ChevalleyLieData.restrictAlong` pulls a Chevalley representation of a based
root datum \((Q,c)\) in universe \(\max(u,v)\) back to a based root datum
\((P,b)\) in universe \(u\). Its inputs include an equivalence \(e:P\simeq Q\)
and the condition that the index bijection takes the support of \(b\) onto
the support of \(c\). This construction lets two realizations in different
universes use the same integral matrices.

The construction is a variant of the transport in `ChevalleyLieDataTransport`.
It keeps the dimension, pulls back the positive functional along the weight
equivalence, and applies its inverse to each weight. The new weights still
generate the lattice since the inverse equivalence is surjective. For each
root index \(j\), all divided powers are those of the root indexed by
\(e(j)\). The weight shifts and Lie bracket identities follow by transporting
roots and their sums. In the nonzero bracket case the inverse index bijection
supplies the required root of \(P\).

The rank-one actions must be defined on coefficient rings in universe \(u\).
For such a ring \(R\), lift the entries of an \(\mathrm{SL}_2(R)\) matrix
to `ULift R`, use the action for the image simple root there, and map the
result back entrywise. Naturality follows by lifting the coefficient
homomorphism. The upper, lower, diagonal and Weyl matrices lift to the
corresponding matrices over the larger ring. Mapping the resulting identities
back commutes with divided exponentials. Compatibility of the equivalence
with reflections gives the correct negative root and Weyl permutation,
and preservation of the pairing identifies the diagonal exponents. The
Weyl conjugation identity uses the original sign.

The `restrictAlong_n`, `restrictAlong_wt` and `restrictAlong_e` lemmas
record the dimension, weights and divided powers by definitional equality.
For finite root index type, the `restrictAlong_toChevalleyData_*` lemmas
give the same formulas after `toChevalleyData`.
