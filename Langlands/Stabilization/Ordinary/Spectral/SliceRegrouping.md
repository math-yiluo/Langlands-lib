# Regrouping the recursive slices along transfer

The distributions in Arthur, *A stable trace formula III*, §4, pp. 44–45,
are indexed by infinitesimal character. In the recursion of *A stable
trace formula I*, §7, (7.11), the terms come from auxiliary groups. This
module proves the summation rule needed when several auxiliary parameters
have one source label. It works with the coordinate maps and translated
radii of `Diagram.Parameters` and `Diagram.Link`.

For a component label map `c` and a further map `q`,
`AdelicDiscrete.ordinarySlice_fibre` sums the slices at labels `ω` with
`q ω = κ` to give the slice at `κ` for the composite map. Realize the
test on a refinement satisfying the estimates. On the support of the
ordinary expansion each class has one label by `DiscretePowers.mem_fibre`.
Pairing the class with that label identifies the coarse fibre with the
disjoint union of the fine fibres. Reindexing the coarse expansion and
applying `HasSum.sigma` gives the claim, including empty fibres.

`Parameters.residualSlice_fibre` lifts this to the recursive subtraction
by induction on rank. Keep the final map `q` fixed while composing the
first map with each successive `push`. The regrouping of the proper sum
then follows from `combine_hasSum` on the auxiliary groups.
`auxiliarySlice_hasSum` takes the first map to be the identity. It sums
individual auxiliary contributions at the translated radius to the linear
form `auxiliarySlice` entering the proper sum. `sliceNull_of_fibres`
applies this formula to each vector in the transfer kernel. If every term
vanishes there, uniqueness of the sum proves the grouped kernel condition.
No injectivity of transfer between parameter sets or stability of these
individual terms is asserted.
