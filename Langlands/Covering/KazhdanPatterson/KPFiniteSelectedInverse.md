# Selected finite inverses for the Weil cover

`WeilHilbertSymbol.kpFiniteSelectedInverse` applies the finite inverse formula to every slice in the span at one selected finite place $v$. The input is induced from a star character and factors as a joint selected function times tails normalized at the identity. The swap interchanges indices `i.castSucc` and `i.succ`. The inducing character and its Weyl conjugate have reciprocal root characters $\chi$ and $\chi^{-1}$ at these indices. The additive Haar measure at $v$ gives mass one to the integers.

The result is `IsKPSelectedLocalInverse` with the full parameter space as its open dense set. Thus the inverse evaluation holds everywhere in the shifted strip. The two denominators are the reciprocal Euler factors, the shift is $n(l_i-l_{i+1})$, and the scale is $|n|_v/q_v^{a(\chi_v)}$.

The proof uses the local splitting data compatible with the supplied topology. The finite cover equivalence preserves projection. Inverting the coordinate of the representative therefore gives a lift of the permutation matrix by `kpSelectedRepresentative_projection`. The inverse representative works as well since the swap is involutive.

By `kpFinitePlaceSelectedSlices`, every selected slice has a principal-series vector and the local central character is the restriction of the adelic character. The identity `kpWeylTwist_eq_conjugateCharacter_kpFinitePlaceAdelicEmbedding`, applied on the local center via `kpFinitePlaceAdelicCenterToPowerCenter`, identifies its Weyl twist with the restriction of the conjugate adelic character. These two equalities supply the central characters in `kpFiniteSelectedContinuationPair`. The norm of the root character supplies its real shift, so that theorem gives both continuations and the inverse evaluation.
