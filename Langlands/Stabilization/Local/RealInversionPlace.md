# The complex factor of the idèle class group

These lemmas give the local coordinates for the real-place argument of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, p. 1253. Write $j$ for `atComplex` and $w$ for its complex
place. The unit `complexUnit` carries a complex number in $\mathbb C^\times$
back to the completion at $w$ via the chosen embedding.

`atComplex_injective` tests a principal idèle supported at $w$ at one
finite place. There its value is one, so injectivity of the field embedding
into that completion makes the principal element one. The coordinate at
$w$ now gives the assertion.

For a quadratic extension $E/F$ and $w$ over a real place, ramification
makes the stabilizer have order two. Since the Galois group has order two
(`card_aut`), the stabilizer is the entire group (`stabilizes`).
Transitivity on places over a given place gives `unique_above`. By
`isConj_of_mem_stabilizer`, the nonidentity element $\sigma$ acts by
complex conjugation under the embedding at $w$. Applying
`relativeIdeleAut_ofCompletion_of_eq` and
`extensionEmbedding_ideleInfiniteCoordinate_of_isConj` from
`Langlands.ClassFieldTheory.Global.IdeleArchimedean` to the single-place
idèle proves `conjugate_atComplex`, namely $\sigma j(z)=j(\bar z)$.
Finally `act_twice` uses functoriality of the action and $\sigma^2=1$,
which holds because the group has order two.
