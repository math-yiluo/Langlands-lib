# Restriction of a full family of singular real roots

`RealReductiveGroup.CorootFamily R n` packages a theta-stable Cartan of split dimension
$n$, a list of $n$ pairwise strongly orthogonal real roots with normalized triples,
and a compact Cartan vector $X$. Every root vanishing at $X$ must be on the list up to
sign. These are the Cartan and root hypotheses used for the decomposition step in
`CayleyCorootDescent`.

Let $P$ have split part equal to the full split part of the Cartan, and let $Q$ have
split part spanned by the first coroot and contained in that of $P$. `CorootFamily.tail`
restricts the remaining triples to the identity component of the zero Levi of $Q$.
`finrank_partialLeviCartan_splitPart` removes one dimension. Projection along the
split line preserves the compact vector by `exists_partialLeviCartanInclusion_eq`.
Strong orthogonality gives commuting compact directions and positive vectors for
distinct indices, hence vanishing cross pairings. This lets us apply `partialLeviTriple`
and `stronglyOrthogonal_partialLevi` to the remaining roots.

For `covers_partialLevi` extend a singular Levi root by zero on the line using
`isCartanRoot_partialLeviExtension`. The extended root is singular at $X$. It cannot
be the first root or its negative since the real part of the first root on its
own coroot is two. Restriction gives one of the remaining roots up to sign.

`tail_corootSign` uses `corootSign_partialLeviTriple` to compare group elements.
For the scalar comparison, a root in the negative count for a surviving coroot
has nonzero pairing with that coroot, since the exponential at zero is one.
If the root also pairs nontrivially with the first coroot, it cannot vanish at $X$.
Indeed a root on the list up to sign can meet only one coroot. This verifies the
hypothesis on discarded roots in `corootParitySign_partialLeviTriple`, proving
`tail_corootParitySign`.
