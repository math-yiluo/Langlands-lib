# Naturality of unnormalized intertwining operators

For a map \(f_i:\pi_i\to\rho_i\) of each inducing block, the induced map
`inducedBlockMap` of `SegmentInducedMaps` applies the same character twist to
the two actions, takes the external tensor map, and applies normalized
parabolic induction. By `inducedEval_inducedBlockMap` of that module this map
is pointwise application of the tensor map.

`intertwiningIntegral_natural` proves the naturality square for the convergent
intertwining integral of Waldspurger, *La formule de Plancherel pour les groupes
p-adiques*, §IV.1, pp. 277–278, in the signed permutation model of `Basic`.
In inversion coordinates the scalar tests of the two vector integrands agree
after pulling smooth linear functionals back along the embedded Levi map.
The uniqueness of the weak integral identifies their representing vectors.
Reindexing the tensor commutes with the maps on the factors, as verified on
pure tensors, so the resulting equality is the square of induced maps with
the permuted data on the target.

In the compact picture the map on the inducing tensor gives one constant
linear operator for every parameter. `unnormalizedPresentation_natural`
continues the square from the common dominant chamber using the polynomial
chart and a presentation of this vertical map with denominator \(1\).
Postcomposition with the constant operator preserves polynomiality on the
target chart. The resulting equality holds after clearing denominators at
every parameter, and `unnormalizedPresentation_value_natural` cancels those
denominators at points where both presentations are regular.

By `inducedBlockMap_surjective` of `SegmentInducedMaps`, block surjections
induce a surjection. In `unnormalizedScalar_of_quotient`, two
naturality squares give the same scalar composition identity on the quotient.
For each vector of the quotient induction, lift it through the surjective
induced map and apply the identity on the lift. The permutation-indexed
identity is natural by substitution of the permutation equality.
