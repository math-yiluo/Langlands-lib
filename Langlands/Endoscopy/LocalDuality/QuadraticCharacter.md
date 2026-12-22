# Characters of the quadratic norm-one torus

Let \(E/F\) be a quadratic extension in characteristic zero, let \(K\) be a
separable closure of \(F\), and fix \(\tau:E\hookrightarrow K\) over \(F\).
For \(T=\operatorname{Res}^{1}_{E/F}\mathbb G_m\),
`quadraticCharacterCoordinate` identifies \(X^*(T_K)\) with \(\mathbb Z\).
It evaluates a character on the cocharacter with coordinate \(1\) at
\(\tau\). This is the integral dual of `quadraticCoordinate` in
`QuadraticKappa`, using the perfect lattice pairing of
`WeilRestrictionNormOneCharacters`.

The two coordinates of a cocharacter sum to zero. Consequently
`quadratic_cocharacter_action` shows that \(\sigma\) acts on cocharacters
by \(+1\) if \(\sigma^{-1}\tau=\tau\) and by \(-1\) otherwise. Applying
`latticePairing_galoisRepresentation_right` to the generator gives the
same sign for \(\sigma^{-1}\) on **characters** in
`quadratic_character_action`. The inverse is convenient for the inversion
set in the Langlands–Shelstad splitting invariant.

`quadratic_character_action_of_iso` extends the formula to any commutative
group scheme over \(F\) equipped with an isomorphism to \(T\). The proof
uses Galois equivariance of precomposition with the inverse isomorphism.
