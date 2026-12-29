# The identity embedding coordinate

Let \(E\) be a finite subextension of the chosen algebraic closure of a
field \(F\) of characteristic zero. In the splitting of the Weil restriction
\(\operatorname{Res}_{E/F}\mathbb G_m\) by embeddings of \(E\), the
distinguished embedding is the inclusion \(i:E\hookrightarrow\overline F\).
`identityCharacter` is the character with exponent one at \(i\) and zero
at every other embedding.

`identityCharacter_pairing` specializes the dot product formula
`WeilGm.embedding_latticePairing_eq_sum` to this indicator function. Its
pairing with `identityCocharacter` is one. With the translate of that
cocharacter by \(s\) it is one if \(s^{-1}i=i\), and zero otherwise, by
the permutation action on the embedding coordinates. The same action shows
that any \(s\) fixing \(i\) fixes `identityCocharacter`.

For a rational point \(x\), `identityCharacter_extend` evaluates this
character after extension to the algebraic closure. The monomial formula
`WeilGm.rationalCharacterEval_extend_eq_prod` reduces to the single factor
\(i(u)\), where \(u\) is the unit corresponding to \(x\) via
`rationalCoeffEquiv` and `inducedPointsEquiv`. This gives a pointwise
test for identifying the unit that occurs in induced-torus normalization.
