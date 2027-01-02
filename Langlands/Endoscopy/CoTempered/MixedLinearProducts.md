# GL products for the mixed endpoint

`MixedLinearProductsStatement` gives the two linear comparisons used in the induction in stages for AGIKMS §7.6 step (c), p. 132. This is a derived assertion about the supplied segment heads over a $p$-adic field. The head convention and the order of the high and low endpoints are those of `StarSegmentCuts`.

`MixedLinearProducts.shape` is the ordered two-block shape with a specified total degree. `block` uses its upper parabolic, diagonal block projection and positive half modulus in the product of `MixedTwoStages`. The given models realize their heads up to equality of ranks.

* For a segment $Δ$ of length greater than one, the full head embeds into the normalized product of the head of the last singleton and the head of the initial segment of length $Δ.\mathrm{length}-1$, in this order.
* For a segment $Γ$ of length greater than one, deleting the lowest member gives a subsegment. The normalized products of these two heads in either order are equivalent as representations in the same total degree.

In the mixed comparison the first split leaves the negative segment. Applying the second assertion to this remainder interchanges it with the interior when the interior is nonempty. No hypothesis on classical parabolic charts enters these two GL assertions.
