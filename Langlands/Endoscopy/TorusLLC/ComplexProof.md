# The normalized local Langlands correspondence for complex tori

`complexTorusLLC` proves `ComplexTorusLLCStatement` by taking the correspondence,
normalization proof and uniqueness proof of [`complexFamily`](Complex.md) as the
three parts of the unique existence assertion. Both the Weil projection and the
reciprocity maps are fixed in the type of this family.

The witness is `complexCorrespondence`. Every complex torus splits, and the
trivial Weil action makes cocycles homomorphisms and coboundaries trivial.
For a cocharacter $\nu$ of $T$ and $u\in\mathbb C^\times$,
`complexCorrespondence_apply` gives
\[
  L_T(z)(\nu(u)) = z(u)(\bar\nu),
\]
where $\bar\nu$ denotes base change to the chosen algebraic closure.
The [split construction](TrivialProjection.md) gives bijectivity and the
equivalence of boundedness with unitarity. Compatibility of base change
with composition gives naturality.

For every finite intermediate extension of $\mathbb C$, the scalar
cocharacter sends $u$ to its image under `complexReciprocity` and extends
to the cocharacter of the unique embedding. The evaluation formula thus gives
the induced-torus normalization in `complexCorrespondence_normalized`.
Finally `complexReciprocity_abelianization` supplies the reciprocity property
used by [`normalized_algClosed_eq`](Uniqueness.md). Every complex torus is induced since its
character lattice admits a basis fixed by the trivial Galois group.
Naturality and surjectivity of the reciprocity maps therefore extend equality
on the normalized factors to equality on all complex tori.
