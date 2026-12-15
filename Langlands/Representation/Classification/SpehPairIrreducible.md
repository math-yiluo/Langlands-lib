# Irreducibility of a product of two Speh representations

`prod_isIrreducible_of_reverseEquiv` proves: let `S` and `S'` be Langlands heads of the
centered multisegments of segments `Γ` and `Γ'`, of lengths `k, k' > 0` and centers
`c' ≤ c`. If the product `S × S'` is isomorphic to the reversed product `S' × S` (written as
the normalized induction over the reversed two-block shape), then `S × S'` is irreducible.

The proof combines the modules before it:

1. `S × S'` is a quotient of a standard module `D.induced` of
   `a = spehSegmentMultisegment Γ k + spehSegmentMultisegment Γ' k'`
   (`isStandardQuotient_prod`).
2. `exists_merged_headOccursOnce` gives a precedence-ordered datum `E` of segment heads with
   the same multisegment whose irreducible quotients occur only once.
   `orderedSegmentHeadProductIndependence` identifies `E.induced` with `D.induced`, and
   `orderedMultisegmentHeadExistence` gives the Langlands head `L` of `E.induced`.
3. Every irreducible subrepresentation of `S × S'` is a quotient of `S' × S`
   (`exists_surjective_reverse_of_injective`), hence, through the given isomorphism, a
   quotient of `S × S'`.
4. `S × S'` is nonzero of finite length (`prod_nontrivial`, `prod_hasFiniteLength`), and
   `isIrreducible_of_headOccursOnce` concludes.

This is the representation-theoretic half of Mœglin–Waldspurger, *Le spectre résiduel de
GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.5, Lemma (ii), the implication "⇐" (printed p. 613),
over a `p`-adic field.
