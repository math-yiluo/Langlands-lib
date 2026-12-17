# Transport of both quotients

`Langlands.Ngo.Counting.modelTransport` proves `ModelTransportStatement`, the comparison between presentations of the orbital model for Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Publ. Math. IHÉS 111 (2010), §1.7, p. 16 and proof of Proposition 8.2.5, pp. 145–146.

Let `H` be the stabilizer of `x` and `J` that of `y`. The measure lives on `H ∖ F`. The right coset relation tests `b a⁻¹ ∈ H`, which is equivalent to `e b (e a)⁻¹ ∈ J`. This gives the quotient homeomorphism sending `H a` to `J (e a)`.

The point comparison in `moveLocus` uses `F ⧸ K` instead. Here the relation tests `a⁻¹ b ∈ K`, so the corresponding homeomorphism sends `a K` to `(e a) L`. The equivalence of the inverse-action tests transports a representative witnessing integrality in either direction. Restricting the resulting equivalence to the locus preserves the equations for the action by left multiplication.

In `moveTransversal`, membership of a quotient point in the image of a coset is expressed by the existence of a stabilizer element satisfying a subgroup membership test. The group isomorphism identifies these tests. Thus the images of the cosets indexed by `S.image e` remain pairwise disjoint on the stabilizer quotient and cover precisely the points passing the integral test.

The proof of `moveModel` restricts the isomorphism to the two stabilizers. It pushes forward the Haar measure and applies `isCompatible_map_equiv` for the simultaneous pushforward of the ambient, stabilizer and quotient measures. The new projection is the old one composed with the inverse stabilizer isomorphism. Its image is unchanged, its kernel is the image of the old kernel and the formula for the pushforward gives the volume equality. Composing the old point comparison with `moveLocus` identifies the fixed twist and its action equations.

Finally the same argument for the inverse isomorphism proves the converse. The two successive pushforwards along each homeomorphism and its inverse cancel by the composition law for measurable maps.
