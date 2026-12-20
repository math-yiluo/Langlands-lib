# Co-temperedness of the two factors

`localFactors` proves `LocalFactorsStatement` of [the statement page](LocalFactors.md). It applies to the ordered pair chosen by the transfer data at each representative, including representatives of the zero class.

## Passing to the blocks

`Index.fits_swap` keeps the same invariant form and checks its invariance after exchanging the two copies of $\mathrm{SL}_2$. The discriminant depends only on the Weil coordinate, so the exchange preserves the determinant condition. The conjugation data for a unitary group also leave both copies of $\mathrm{SL}_2$ unchanged.

Consequently `Index.coTempered_iff_deligne` can test any representative $\rho$ of a parameter. If the parameter is the swap of a tempered class, an intertwiner transports triviality to $\rho((1,d),1)$ for every $d$. Conversely the swapped representative has trivial Arthur action. Swapping a representative of the prescribed type shows that its class still has the required type, and a second swap recovers the original class.

Restrict the character decomposition in `Presents` to $d\mapsto ((1,d),1)$. `DeligneDetection.trivial_iff` tests triviality by adding nonnegative integral defects for all block occurrences. This proves the equivalence with `TrivialDeligneBlocks` even with repeated constituents (`PacketTable.coTempered_iff_blocks`).

## Twisting and descent

At the identity of the Weil group the scalar in `WeilTwists` is one. Invariance of trace under change of basis gives `DeligneTwist` (`PacketTable.deligneTwist_of_weilTwists`). For each occurrence in a twisted factor, `Side.coTempered_of_le` finds its preimage before twisting. Equality of restricted traces gives equality of defects by `DeligneDetection.defect_trace`, so trivial action on that preimage implies trivial action on the occurrence. The criterion above then applies to the key of the factor.

Finally `Generic.split_blocks` partitions the ambient multiset. The table's dimension laws give `Generic.TwistDimensions`, and `Generic.factor_dimension` converts the dimension of each twisted multiset to the original dimension. Additivity gives the degree identity. For a nonzero quotient class, `Generic.splitDescent` gives both strict inequalities. Each half is a submultiset, which supplies the inclusion for the co-temperedness argument.
