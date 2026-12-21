# The two signed extensions on identified segment models

`familyMiddle` is the ordered induction of the residual representation and `halfPair` of the base. The outer exponents are both zero. The inner pair carries the exponents $-1/2$ and $1/2$, in that order.

This is a reduction for the mixed block in AGIKMS, Proposition 4.5.2 and Corollary 4.5.3 (pp. 94–96). It uses the given Arthur actions on all four endpoints. It assumes the ordinary terminal comparison for products, an identification of the original kernel with a tempered row, an identification of the middle with the standard module of the source, and terminal signs on the kernel and quotient. The sign on the kernel is `MixedCross.sign lift R` for the original family `R`. The scalar on the quotient is the supplied `β`.

`ArthurRow.dualOfSwap` transfers a support degree along an equivalence by realizing the source as a quotient of the chosen model. The ordinary class equality up to sign gives an equivalence of the terminal object with the swapped row by `SupportAt.dualAt_iff`. The proof then transports the source back. `ArthurRow.presentedSwap` uses a Langlands head presentation of the source and a supercuspidal support of the target. Irreducibility gives the reverse comparison by involution.

* `SegmentRow.signedSingle` identifies the terminal middle with the pair of opposite half twists of the given socle. Applying `RowModels.single` gives the nonsplit extension with its signed operator.
* `SegmentRow.signedFamily` takes a centered segment and a residual Langlands head with centered multisegment. It uses ordinary swaps for the residual and isolated diagonal rows, together with an equivalence identifying the latter source with the isolated kernel. The two preceding lemmas supply the input to `SegmentRow.comparisons`. This gives the terminal models and an injective isolated map. `RowModels.family` applies to the product sequence and realizes the inclusion as the induced map after an equivalence of the given subrepresentation with the product model.

The family argument keeps both orders of induction explicit. The residual factor is on the right before duality and on the left in the signed extension. The proof makes no assertion here that arbitrary rows satisfy the ordinary identifications or the terminal sign assumptions.
