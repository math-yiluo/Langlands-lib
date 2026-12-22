# Computing the elliptic coroot and pullback for SL₂

`Langlands.Endoscopy.Cover.EndoscopicSL2.orbit` proves `OrbitStatement`.
It implements the coroot description in Kaletha, *Covers of reductive groups
and functoriality*, §3.1, (3.1.1)–(3.1.3) and Remark 3.1.5, pp. 45–47,
with the symmetric orbit cover of Kaletha, *On L-embeddings and double
covers of tori over local fields*, §3.1, Definition 3.1.1, pp. 1236–1237.
See [the statement](EndoscopicSL2.md) for the source versions and coordinates.

The explicit root groups in `Data.SL2EllipticTorus` give the adjoint
reflection matrix with parameter $c^2$ (`reflection_val`). Multiplying it
on the right by the reflection at $1$ gives $\operatorname{torus}(c^2)$.
Apply this at $ac$ and at $a$, and cancel the reflection at $1$ on the
right. The coroot word therefore equals $\operatorname{torus}(c^2)$ at
every pinning scale $a$ (`corootWord_eq`). By definition the dual
embedding is `torus` applied after the dual coordinate, so the exponent
condition reads $\operatorname{torus}(c^2)=\operatorname{torus}(c^m)$
for all $c$. Evaluating the first diagonal entry at $c=2$ and using the
strict increase of $2^m$ on the integers proves uniqueness of the exponent.

A square root of $1/2$ realizes the chosen Weyl representative as a
reflection. The section `weylHom` is multiplicative, so its factor set is
trivial. In the endoscopic group every lift is a torus element times this
section. The torus element centralizes the coroot, and the nonidentity
Weyl representative acts by inversion. Membership in the stabilizer of
the embedding of the quadratic extension decides between the two actions.

`EllipticSL2.scheme` supplies maximality. `dualEmbedding_range_datum` and
`dualEmbedding_quadraticKappa` identify the connected dual group and the
specified endoscopic element. After replacing the exponent by $2$,
`orbitEquiv` applies `rationalTorusEquiv` in the first coordinate and
leaves the class modulo scalar norms fixed. The pullback equation is
preserved in both directions, giving an isomorphism of groups of points
with `EllipticSL2.rootCover`.
