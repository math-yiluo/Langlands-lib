# Totally complex cyclic globalization with two split finite places

`Langlands.BaseChange.cyclicGlobalizationWithSplitPlacesTC` proves
`Langlands.BaseChange.CyclicGlobalizationWithSplitPlacesTCStatement` in
independent universes for the two local fields.
[Statement](CyclicGlobalizationWithSplitPlacesTCStatement.md)

The residue prime and the p-adic embedding of the local base give a scalar
tower from `ℚ_[p]` to both local fields. The two supplied topologies agree
with the p-adic module topologies by finite dimensionality.
`totallyComplexGaloisRealization` then gives the global fields, the unique
upper place at the distinguished completion, and the isomorphisms of
completions and of Galois groups. The inverse image of `σ` under the Galois
group isomorphism has order equal to the global degree. It generates that
group, so its fixed elements are precisely the image of the global base.

`equivariant_tensor_comparison` uses the unique upper place to identify the
completed tensor product bicontinuously with `E`, preserving the scalars and
the actions. `distinguishedCompletionGlobalization` transfers this
comparison to the actual upper completion and its automorphism. Every upper
infinite place is unramified because its lower place is complex.
`cyclicShiftSplit_infinite` therefore supplies the cyclic shift
coordinates at each lower infinite place.
`exists_cyclicShiftSplit_finite` gives the finite split places successively,
first excluding the distinguished place and then excluding it together with
the first split place. Compactness of the two additive adelic quotients is
`compactSpace_adeleQuotient`.
