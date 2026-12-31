# Assembled parameters under pinned Weyl pullback

For the symplectic and odd special orthogonal groups over the reals and
complex numbers, and for real quasi-split unitary groups, this module
computes the parameter of a pinned change of Levi with imaginary twists.
The conventions come from AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, §§1.7 and 2.5. The theorems
assume a unitary source action and a source Levi parameter with the
factor identifications in `IsBCLeviParameter` or `IsUnitaryLeviParameter`.

`RealLevi.pinnedBC`, `ComplexClassical.pinnedBC` and
`RealLevi.pinnedUnitary` pull back the source action along the inverse
conjugation `leviConjugation` of the corresponding smooth Weyl lift.
They multiply this action by the imaginary determinant powers in the
target chart, with one real exponent per target GL block and trivial
residual character. The hypothesis on the signed block map is
`BC.Corresponds` or `Unitary.Corresponds`. For a relative permutation
such a map exists by `bcTits_exists_pullsBack` or
`unitaryTits_exists_pullsBack`.

The three `pinned` theorems give a bounded target parameter and relate
its assembly to the source assembly. The residual parameter is unchanged
under the identification of equal ranks. The permutation is the inverse
of the target-indexed block readout. On a negative block the parameter
change uses the inverse transpose for types B and C and the conjugate
inverse transpose for the unitary group. `IsSignedImage` gives the real
Weil matrix formula and `permuteCharacters` records the change in the
complex characters, including the twists.

The proof applies the corresponding `permute` theorem to the given
parameter. `bcTits_pullsBack` and `unitaryTits_pullsBack` compute the
lift action on group elements. The pinning identities `real_unpins`,
`complex_unpins` and `unitary_unpins` then allow `pinned_model` to
transport the Hilbert tensor realization through a unitary isometry.
This leaves the individual GL and residual factors, their temperedness
and their parameters intact, so the same target assembly applies to
the twisted lift pullback.
