# Oriented a-data on the quadratic norm-one torus

Let \(E=F[\omega]\), with \(\omega^2=d\) nonsquare over a field \(F\) of
characteristic zero. Fix a separable closure \(K\), an embedding
\(\tau:E\to K\) and \(s\in F^\times\). Let \(c\) denote the integral
coordinate `quadraticCharacterCoordinate` on the character lattice of
the norm-one torus over \(K\).

Given a character \(\alpha\), set \(A=2\tau(\omega)s\). The function
`orientedADatum` gives \(a_\beta=A\) when \(c(\alpha)\) and \(c(\beta)\)
are both positive or both nonpositive, and \(a_\beta=-A\) otherwise.
In particular \(a_\alpha=A\). Taking \(\alpha\) to be the transported
simple root gives the desired positive value for the splitting calculation.

For every nonzero character \(\beta\), `orientedADatum_neg` proves
\(a_{-\beta}=-a_\beta\) by the sign test in \(\mathbb Z\).
`orientedADatum_galois` proves \(a_{\sigma\beta}=\sigma(a_\beta)\).
Indeed `quadratic_character_action` at \(\sigma^{-1}\) and
`fixes_embedding_iff` show that \(\beta\) is fixed or negated according
as \(\sigma\) fixes or moves \(\tau(\omega)\). In the second case
\(\sigma(\tau(\omega))=-\tau(\omega)\) since their squares agree.
The same sign therefore acts on \(A\).

These two identities are the laws of Langlands and Shelstad,
*On the definition of transfer factors*, §2.2. `isADatum_oriented` applies
them to `rootFinset` for a homomorphism of the norm-one torus into any
affine group scheme over \(F\). It only uses the exclusion of the zero
character from the root set.
