# The mixed sequence with an additional tempered factor

The proof of Proposition 4.5.2 in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, pp. 94–95, adjoins the remaining factors to the length-two exact sequence. `TwistedAubert.GLComplex.Original` adds simplicity of the ends and scalar endomorphisms of the middle to `InputSequence`. Its `extension` is nonsplit on the given maps by `extensionOfScalarEnd`.

## Adding a centered product

Let $P$ be the Langlands head of a multisegment $A$ of center-zero segments, and let $\Gamma$ have center zero. Write $d$ for a segment product with the two segments $\Gamma[1/2],\Gamma[-1/2]$ as its multisegment, and assume that $Z$ is its Langlands head. Let $e$ be a product of segment heads with all segments centered at zero. Given an `InputSequence` on $e.\mathrm{induced}, d.\mathrm{induced}, Z$, `Original.withTempered` constructs an `Original` on

$$P\times e.\mathrm{induced},\qquad P\times d.\mathrm{induced},\qquad P\times Z.$$

Both ranks are positive. The maps are the ones obtained by `InputSequence.leftProduct`. The intended $e$ is the union and optional intersection from `InputSequence.linked`. The hypotheses here include its centered description and the input sequence. With no extra factor the original linked sequence already has the required properties.

## Proof

`unitary_speh` removes the zero twist from the unitarizability theorem for a centered Speh head. The case of one segment gives unitarizability of every center-zero segment head using the one-block product isomorphism. Bernstein's unitary product theorem gives irreducibility and unitarizability of the product of these heads (`centered`). An irreducible product with Langlands head $P$ is isomorphic to $P$, giving the same properties for $P$ (`centered_head`). The case of Speh length two gives unitarizability of $Z$. Applying Bernstein's theorem to the two products at the ends now gives their irreducibility.

For the middle term, `standard_middle` uses the fact that precedence requires the second center to exceed the first by at least one. Thus no member of $A$ precedes either half-twist of $\Gamma$. Concatenating the standard covers in this order gives a standard cover of the product by `SpehPair.IsStandardQuotient.prod`. The proof identifies the binary normalized functor on these positive ranks with the two-block product, using equality of their factor families. The resulting cover yields scalar endomorphisms by `scalarEnd_of_standardQuotient`. This argument concerns the original induction. Compatibility of its Aubert image with induction requires separate work.
