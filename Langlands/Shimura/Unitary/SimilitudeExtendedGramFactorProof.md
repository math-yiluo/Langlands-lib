# Descent of Gram factors over the extended field

`extendedGramFactor` proves `ExtendedGramFactor` by applying `SchemeModel.exists_similitudeGramFactor` over $L$. This supplies the extension-field form of the Hasse principle used in the twisted fibre calculation of Clozel, *The fundamental lemma for stable base change*, Duke Math. J. **61** (1990), pp. 285–286, (6.6)–(6.11).

Write $E=M\otimes_k L$ and $B_L=L\otimes_k B$. Commuting the tensor factors gives the field structure on $E$ from the hypothesis. The equivalence $B_L\simeq E\otimes_M B$ over $E$ transfers finite dimensionality, simplicity and centrality. Tensoring the conjugation of $M$ with the identity of $L$ gives a nontrivial automorphism of $E/L$, since the map from $M$ is injective. By uniqueness of the nontrivial quadratic automorphism this is conjugation on $E$. The involution on $B_L$ induces it, as can be checked on pure tensors.

For each place $v$ of $L$, evaluation gives an $L$-algebra map $f$ from $S=L\otimes_k\mathbb A_k$ to $L_v$. The map $S\otimes_k B\to L_v\otimes_L B_L$ carrying $a\otimes b$ to $f(a)\otimes(1\otimes b)$ respects the involutions and sends extended elements of $B_L$ to their local images. Applied to the given factorization it gives a Gram factor and a scalar at $v$. The Hasse principle over $L$ now supplies both factors over $L$.
