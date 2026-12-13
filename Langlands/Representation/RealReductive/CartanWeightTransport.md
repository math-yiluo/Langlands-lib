# Transport of the unique shift from the compact Cartan

Knapp, *Representation Theory of Semisimple Groups* (1986), printed p. 462, uses translation to describe the exponents of a limit of discrete series. This module derives the weight selection needed in `TranslatedCartanNumerator` from the compact lowest weight and a transport between Cartans.

## Transport hypotheses

`IsCartanWeightTransport` concerns a complex linear map $\tau$ on complex-valued real Cartan forms. The source Cartan is compact with a specified positive system. For every parameter the compact central character must equal the slice parameter character of the complexification of its image. A single linear automorphism of the given module must take every weight vector of weight $\nu$ to one of weight $\tau\nu$. The assertion is relative to that module. The identity map satisfies these conditions on the source Cartan.

`cartanSliceFormLinear` packages complexification in slice coordinates as a linear map. `compactCartanSliceBasis_rho` follows the half sum computation in `CompactCartanSliceChamber`. The positive indices correspond bijectively to the positive root labels, so the two half sums agree after complexification. Subtracting these half sums and using the comparison of Verma characters in `CompactCartanSliceCentralCharacter` proves `cartanSliceParameterCharacter_compact`.

## Weight selection

`hasCartanWallShiftBasis_of_transport` assumes a connected group, an irreducible finite dimensional tensor factor with its Harish-Chandra action, a nonzero lowest vector of weight $-\mu$, and a dominant purely imaginary parameter $\lambda$. The lowest vector is cyclic, so the compact weights are of the form $-\mu+\sum\alpha$ for lists of positive roots and the lowest weight space is one dimensional. Choose a basis containing the lowest vector and transport it.

If a shifted weight reaches the target orbit, the central characters coincide by `cartanSliceParameterCharacter_eq_iff`. Transport identifies this with equality of the compact characters for $\lambda+\sum\alpha$ and $\lambda$. Evaluation at the trace Casimir forces the list to be empty by `eq_nil_of_traceCasimir_eq_of_add_sum_positive`. The lowest weight line now singles out the basis index. Conversely its shift gives $\lambda$ exactly.

`exists_perm_cartanSliceForm` transfers the Lie action to the exponential chart and uses `exists_perm_weightBasis` to permute the transported basis weights with multiplicities under each Weyl element. Hence uniqueness holds at all Weyl translates. Exponentiating the Lie action on the basis gives the slice eigenvalue condition on the Hilbert space. This construction requires the specified transport for the destination Cartan.

Source `knapp-1986-representation-theory-semisimple-groups`, SHA-256 `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
