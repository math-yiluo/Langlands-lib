# Indexing the centralizer by absolute weight

The signs of a spectral class are indexed by chamber weights. The plane signs in a presentation of a placed exponent are indexed by the target planes of the placement. `Presentation.reindex_move` relates the two conventions. For two moves $a,b$ in the same chamber with presentations $S,T$ of their respective exponents, it proves

$$T.E(\operatorname{pushSigns}(b,u))=S.E(\operatorname{pushSigns}(a,u))$$

for every list $u$ of signs in chamber order. The hypotheses only require the two presentations. They place no restriction on whether the moves have the same flip parity.

The proof compares the normal forms through the matrix of $T.g S.g^{-1}$. Restricting the intertwining relation to the complex subgroup of the real Weil group shows that every nonzero entry joins axes of equal signed weight, by separation of circle powers. Consequently the matrix intertwines any two plane signs which agree at all equal absolute weights. For the two placements the weight embedding of the chamber is injective, so the inverse permutations recover the same source plane at each such entry. The argument allows both axes of a zero weight plane to mix.

`unpermuted` retains the flips of a move, restoring the absolute weights to chamber order. By the parity criterion for a matching discrete sum the exponent remains oriented. Since pushforward for the identity permutation is trivial, `unpermuted_eq` gives equality of the centralizer identifications for any such presentations, even with different flips. The resulting `Presentation.label` is the character of the special occurrence quotient given by `componentLabel`. Equality on the image of the surjective projection proves its independence of the presentation for a fixed chamber, decomposition and relative signature. No identification of spectral classes for different real group models is used here.
