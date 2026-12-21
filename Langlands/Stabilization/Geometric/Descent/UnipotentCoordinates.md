# Uniqueness of unipotent coordinates

In *A stable trace formula II. Global descent formulas*, §1, pp. 11–12,
14 and 16–17, Arthur uses unipotent basis distributions, including vectors
outside the orbital basis. To transport a basis vector under an action on
distributions one needs uniqueness of its index. The bases of
`DistributionBasis` directly give uniqueness within a single semisimple
part. The following argument shows that this suffices for all unipotent
vectors together.

For identity classes in two components, take the identity lift in each.
Every frame isomorphism carries the second geometric identity to the
first, so the classes belong to the same part. Conversely, the identity
condition is constant within a part by `identity_iff_of_mem_stablePart`
in `UnipotentBlocks`. Thus any part containing an identity class is
exactly the set of all identity classes, which proves uniqueness whenever
such a part exists.

If $p$ is this part, the invariant vectors indexed by `Γunip` belong to
`U p`, so their span `Dunip` lies in `U p`. Conversely, the subspace
`unipPart p` equals the full space in this part. Its inclusion in `Dunip`
gives the reverse containment. The invariant basis and the extended
endoscopic basis in `U p` are each injective and inclusion into the test
dual preserves that property. Restricting the second embedding to stable
indices gives `stableUnip`. Together with `invariantUnip` this realizes
the two sets of indices by their original normalized linear forms. The
argument uses no independence between distinct semisimple parts and
imposes no orbital restriction.
