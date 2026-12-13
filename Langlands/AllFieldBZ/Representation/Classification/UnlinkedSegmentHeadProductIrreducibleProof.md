# Irreducibility of unlinked products of special heads

`Langlands.AllFieldBZ.Classification.unlinkedSegmentHeadProductIrreducible` proves `UnlinkedSegmentHeadProductIrreducibleStatement`. The statement page identifies the result with the sufficient direction of Kudla, §1.2, Theorem 1.2.5(d). Each supplied block is a head of the increasing induction of its segment. The proof uses the given order, allows repeated or nested segments, and imposes no central character norm condition.

The argument adapts the highest derivative strategy of `Langlands.Representation.Classification.UnlinkedSegmentHeadProduct`. The two support calculations below use the all-field mirabolic pairing with the determinant twist already incorporated in the dual product.

## A constituent has full level

Choose a unitary additive character. Write $P$ for the given product of positive total degree $n$ and $\omega$ for an irreducible subquotient. Let $k$ be the level of its mirabolic restriction, so $0<k\le n$ and $\omega^{(k)}$ is nonzero. Exactness makes this derivative a subquotient of $P^{(k)}$, which has finite length by `HeadDerivative.product`. Thus $\omega^{(k)}$ has an irreducible subrepresentation $\sigma$. Its supercuspidal support multiset $s$ can be chosen so that the underlying set $S$ is a union of terminal truncations of the original segments.

Suppose $k<n$. Then $S$ is nonempty because the ranks of the cuspidal data sum to $n-k$. Use the pairing of the mirabolic restriction of $\omega$ with that of $\omega^\star=\nu\omega^\vee$, with $\nu$ the normalized absolute determinant and $\vee$ the smooth dual. The restriction embedding is the identity. `exists_derivative_hom_contragredient` applied to the inclusion of $\sigma$ yields a nonzero morphism

$$
(\omega^\star)^{(k)}\longrightarrow \sigma^\vee.
$$

Its target is irreducible by admissibility and smooth duality, so the map is surjective. By `SegmentProductDatum.twistedDual_subquotient` and exactness of the derivative, $\sigma^\vee$ is a subquotient of the order $k$ derivative of the transformed product. Its factors are again heads by `twistedDual_heads`. A second use of `HeadDerivative.product` gives terminal truncations of the transformed segments. By uniqueness of supercuspidal support in positive rank their union is the set of duals of members of $S$. This is `HeadDerivative.paired_support`.

Apply the involution $\rho\mapsto\nu\rho^\vee$ to this last union. The truncations become initial truncations of the original segments, and their union is $\nu S$. Since $S$ was a nonempty union of terminal truncations, `segmentTruncationObstruction` gives a linked pair. This contradiction proves $k=n$, so every irreducible subquotient of $P$ has nonzero full derivative.

## From full level to irreducibility

Order zero in `HeadDerivative.product` gives finite length of $P$. The individual full derivatives are lines by `HeadDerivative.top_line`, and `finiteProductTopDerivativeLineEquiv` gives a line for the full derivative of $P$. The exact functor criterion `ExactFunctorIrreducibility.isIrreducible_of_finrank_obj_eq_one` applies because of nonvanishing on every irreducible subquotient. It yields the asserted irreducibility.
