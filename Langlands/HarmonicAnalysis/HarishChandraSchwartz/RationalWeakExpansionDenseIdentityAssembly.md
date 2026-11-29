# The dense weighted identity from the unweighted identity at regular points

`WeightedWeakExpansionDenseReductionStatement` states the implication to
`WeightedWeakExpansionDenseIdentityStatement` from the unweighted formula
`UnweightedRegularPointIdentityStatement` at regular points,
`RegularUnitaryTwistDenseStatement`, and `LowerCoefficientCompactPictureStatement`. The
given weighted extensions yield a dense locus on which all the unweighted values of
Waldspurger V.1.1 can be evaluated.

`weightedWeakExpansionDenseIdentity_of_inputs` takes the central character from
square integrability and nonzeroness from irreducibility, then applies regular twist density.
The lemma `upperPackageDensity_ne_zero_of_squareIntegrable` gives nonvanishing of the upper
rational Plancherel density. For each Weyl
index, `exists_dense_cExtensionAt` uses this nonvanishing and the supplied
weighted extension to produce unweighted extensions on a dense open set.
The intersection of these finitely many dense open sets is dense and open.
Intersecting it with the regular twists again gives a dense set. Its image
under the orbit map is dense by `dense_orbitMap_image`.

At a point in this image, choose the unweighted extensions for the witnessing
twist and apply the unweighted identity. Multiplication by the upper weight
distributes over the finite Weyl sum. The lower comparison and `IsWeightedCSection` express
each lower orbit coefficient by applying the lower coefficient map to the weighted
continuation value. Evaluating `weightedCValueRelation` on the
upper compact-picture vector and applying the lower coefficient at the chosen
Levi point identifies the two weighted summands by linearity.

This reduction uses the weighted form in the proof of Waldspurger VI.3.1, printed
p. 304, with the unweighted formula of V.1.1 and the weight relation of V.2.3.
