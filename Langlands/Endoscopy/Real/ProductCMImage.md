# Standard image of the finite formal sum

## The test on classes

`Presents` asks for representatives of the local classes whose generic
blocks, with Arthur multiplicity parameter one, assemble to the supplied
formal sum. For one fixed enumeration of all their coordinates and for
every element of the local source, the direct sum of those matrices must
equal the first component of `standardMap` applied to the two proposed
factors and that element. Both witnesses are chosen before quantifying
over the local source. The representatives and the enumeration are
existential, so the test uses only the supplied formal sum of classes.

`StandardImage` applies this test with the conventions for the marked
product in `ProductGlobalization`. The alternating side satisfies
`ForOddSO`. In even orthogonal dimension the second side satisfies
`ForEvenO` with the specified determinant and the embedding has trivial
twist. In odd orthogonal dimension it satisfies `ForSp` and the second
block of the embedding carries the specified twist.

`FiniteStandardImage` uses the local reciprocity pullback of a character
$\eta$ with $\eta^2=1$. In the even case it also requires $\eta$ to be
the finite component of the character of the given discriminant. The odd
case uses $\eta$ directly as the embedding character.

## Verification for the CM construction

`CM.Family.standardImage` uses the two factors of `ProductCMFactors` and
the representatives `diagonalRep` defining `finiteRows`. In both cases
`Family.transfer` from `ProductCMTransfer` gives the simultaneous matrix
identity. The twist condition follows respectively from multiplication
by one and `Family.embed_spChar`. The proof of
`CM.Family.finiteStandardImage` supplies the order-two and discriminant
conditions from `Family.eta_sq` and `Family.productDet_eq_character`.
`CM.Realization.standardAtFinite` transports this conclusion to the
localized sum of the lift via `Realization.atFinite`.

## Scope of the comparison

`Setting.AcceptsStandard` is a separate hypothesis that the finite image
predicate of a given setting follows from this standard representation
test. The module proves no identification with a pinned L-embedding.
Under this hypothesis `CM.Realization.compatible_iff` reduces compatibility
at the constructed discriminant to the central tests and global image.
`CM.Family.single_of_standard` applies that equivalence in
`Family.single_of_realization`, retaining its sign conditions and the
requirement of actual cuspidal labels with all prescribed localizations.
