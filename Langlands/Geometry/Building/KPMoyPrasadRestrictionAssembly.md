# Prescribing the restrictions of a homomorphism on a Moy–Prasad quotient

`UnramifiedMoyPrasadRestrictionAssemblyStatement` concerns the group
over \(K=F^{\mathrm{ur}}\) at \(0<r\le s\le 2r\). Fix a commutative
target group \(A\). Suppose there is a homomorphism to \(A\) from the
image of \(T(K)_r\) and one from each indivisible root block
\(U_{a,x,r}U_{2a,x,r}\). Each homomorphism must kill the corresponding
depth-\(s\) subgroup. There is then a unique homomorphism from
\(G(K)_{x,r}\) to \(A\) that kills \(G(K)_{x,s}\) and restricts to the
given homomorphisms. The restriction clauses use the inclusions of the
factors into \(G(K)_{x,r}\) and evaluate on subgroup representatives.

The universal property comes from the direct product description in the
proof of Kaletha–Prasad, Theorem 13.5.1. Ordered factorization
(`minimalCongruentMoyPrasad_exists_orderedFactors`) gives representatives
in the torus image and root blocks. The commutator bound
`minimalCongruentMoyPrasad_commutator_le` and \(s\le 2r\) make the
depth quotient abelian, so multiplication of the factors induces a
homomorphism from the product of their depth quotients.
`UnramifiedMoyPrasadOrderedFactorsStatement` is the explicit premise that
an ordered product lies at depth \(s\) exactly when all its factors do.
It gives injectivity of the product map. A homomorphism out of that product
is determined by its restrictions, since there are finitely many factors.

Source is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition 7.3.12(5), Proposition 13.2.5(3)–(4) and the first product
display in the proof of Theorem 13.5.1 (printed p. 475, PDF p. 506).
The retained book is `kaletha-prasad-2023-bruhat-tits-new-approach`
(SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
