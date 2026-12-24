# Function fields of the diagonal cover

For either side \(s\) of a diagonal pencil of positive exponent \(n\),
let \(B=P.\mathrm{rationalPatch}(s)\) and \(A=P.\mathrm{deckFixed}(s)\).
Take compatible fraction fields \(E\) of \(B\) and \(F\) of \(A\).
The action of \(G=\mu_n(K)\) on \(B\) extends to fractions, and
`deck_isGaloisGroup` applies the fraction field theorem for the
ring action established in `DiagonalQuotient`.

Consequently \(E/F\) is finite Galois. Its degree is \(n\), since
the pencil supplies a primitive \(n\)-th root of unity in \(K\).
`deckEquiv` identifies \(G\) with \(\operatorname{Gal}(E/F)\).
`deckEquiv_apply` shows that the automorphism corresponding to \(\xi\)
acts on the image of \(B\) by `rationalDeck` at \(\xi\).

Given a tower \(F\subseteq E\subseteq\Omega\), `deckProj` restricts an
automorphism over \(F\) to \(E\) and uses the inverse of `deckEquiv`.
Restriction is surjective when \(\Omega/F\) is normal.
`deckProj_apply` gives the action on the image of \(E\), and
`deckProj_on_chart` specializes this to functions in \(B\).
`mem_ker_deckProj` characterizes the kernel by pointwise fixation of
the image of \(E\), using injectivity of the field embedding.
