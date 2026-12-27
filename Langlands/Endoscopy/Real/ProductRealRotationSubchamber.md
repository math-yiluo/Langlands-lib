# Parity quotients as character sums on a smaller Cartan

`Frame.signedClassSum` multiplies the sum of `classCharacter` over the oriented classes by the compact Cartan numerator sign for the chosen positive system used twice. The sum is evaluated at a Cartan point, with Haar measure on the norm-one subgroup `R.zeroGroup`. This sign is its own inverse.

`Frame.ratio_eq_classSum` identifies a single `SignBlock.ratio` with this signed sum. The group giving the sum satisfies `IsConnectedRealPoints`. This is a condition on the real points of the algebraic hull. It allows a disconnected ambient group. It has a compact Cartan with preconnected subgroup, a Cartan positive system and a frame with independent real forms. The chamber has even ambient orthogonal degree. The discrete real data must match the given orthogonal section and the chamber exponent must have the prescribed oriented spectrum. The Cartan point must be regular. An order isomorphism from the block indices to the chamber indices identifies the weights and coordinate values, and the parity scalar equals the product of flips of that exponent's move.

The proof derives this comparison from `Frame.classSum_eq_alternant`. Simultaneous reindexing of rows and columns preserves each power determinant. The order isomorphism preserves the ordered trace differences in `SignBlock.delta`. `SignBlock.alternant_sum` converts the determinant projection into a sum over permutations and flips. Restricting it to the subtype with the given parity yields `Chamber.parityAlternant`. Finally `delta_eq_denominator` applies in even degree and the two compact Cartan signs cancel.

The reindexing identity applies also to empty blocks. The character interpretation makes no existence claim for matching smaller data or orientations.
