# Products over varying decomposition groups

This is a conditional reduction for Halleck-Dubé, Theorem 16.6. It combines
the global weighting of Definition 16.9 and Remark 16.10, splitting and
cancellation as in Lemmas 16.14–16.15, and the auxiliary root orders used
in §16.4, especially Lemmas 16.17 and 16.22. The list construction and
descent via `LargeAuxiliaryBlocks` are internal to this reduction.

Fix the retained local data. Each `LocalFactor` supplies a local field of
the same characteristic, a finite unramified quotient and a homomorphism
to the retained group. The positive degree $d$ is supplied separately.
The ordinary coefficient is `DecomposedPlace.character`, evaluated at the
inverse parameter. Induced rows and proper Levi rows use coefficient one.
The integral regular parameter comes with a toral representative for which
the complementary product has order zero or `TransverseOrders` holds.

The two scalar hypotheses are a common nonzero mass and, at each transverse
root outside the Levi with rational value of order one, a common first
moment normalized by the local projected length. `comparison_of_orders`
gives a descended block in every row realizing the projected local
integrals with height scaled by $d$. For any Levi, choose a face with its
flat. Descent computes the Levi entry on that face from the underlying
measured block alone. This proves `LeviBlock.block_injective` and then
`LocalFactor.auxiliary_unique` by applying it on each row.

`LocalFactor.product` takes the product of these blocks, with the point of
mass one for the empty list. `comparison_product` uses the convolution of
auxiliary comparisons, so compatibility on all removed rows, the removed
comparison and nonvanishing follow. `Whole` requires equality of the
original and expanded integrals at every Levi on the full partition.
Given this equality and `LocalFaceModelStatement`, `LocalFactor.equation`
applies cancellation at the retained parameter. The list need not encode a
bijection with the places of the partition. A geometric application must
establish `Whole` for its actual partition, factors and degrees.

`LargeProduct` asks for a scalar diagram and such a whole comparison on
each sufficiently large unramified extension of degree one modulo the
group order, the diagram period and a positive auxiliary modulus, given a
regular Cartan choice at infinity. The bound and modulus can depend on the
original parameter. `LargeProduct.toLargeAuxiliary` supplies the removed
comparisons there. `LargeProduct.equation` uses scalar descent back to the
original field, assuming normalized original models and face models over
the extensions. `standard_of_large_product` applies this argument for every
integral regular parameter. This module does not supply the scalar tests,
the global whole comparison, or the face model theorem.
