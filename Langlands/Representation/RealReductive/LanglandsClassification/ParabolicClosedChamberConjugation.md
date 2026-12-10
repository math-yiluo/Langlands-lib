# Compact conjugation of parabolic pairs into a closed minimal chamber

`ParabolicPair.compactConjugate` transports the split subspace and regular
element by the adjoint action of an element of the maximal compact subgroup.
The dual action matches the root spaces and preserves their signs on the
transported regular element. This transports the parabolic subalgebra and
therefore its normalizer, as expressed by
`ParabolicPair.parabolicSubgroup_compactConjugate`.

`ParabolicClosedChamberConjugationStatement` places the conjugate regular
element in the closed positive chamber of any prescribed minimal pair. Its
proof uses `minimalPositiveChamberConjugation`. The split subspace of the
minimal pair commutes with the resulting regular element, so it centralizes
the entire conjugate split subspace by regularity. Maximal abelianness of the
minimal split subspace then gives the split inclusion.
