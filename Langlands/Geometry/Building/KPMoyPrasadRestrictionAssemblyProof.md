# The restriction assembly property of the unramified Moy–Prasad quotient

`unramifiedMoyPrasadRestrictionAssembly` proves
`UnramifiedMoyPrasadRestrictionAssemblyStatement` at arbitrary universe
`u`. For \(0<r\le s\le 2r\), it extends prescribed homomorphisms from
the depth-\(r\) torus image and indivisible root blocks to a commutative
group, assuming each homomorphism kills its depth-\(s\) factor. The
ordered depth-\(s\) criterion is a hypothesis.

Write \(J_t\) for the Moy–Prasad subgroup at depth \(t\).
`minimalCongruentMoyPrasad_commutator_le` and antitonicity give
\([J_r,J_r]\subseteq J_{2r}\subseteq J_s\), so \(J_s\) is normal in
\(J_r\) and \(Q=J_r/J_s\) is commutative. A generic cocharacter gives
finite lists of negative and positive indivisible roots. The subgroups `assemblyPieceGroup` give the torus and root blocks at each depth. With the torus
between the lists, `minimalCongruentMoyPrasad_exists_orderedFactors`
expresses each element of \(J_r\) as an ordered product of factors.

Multiplying the images in \(Q\) gives a homomorphism \(m\) from the
finite direct product of the depth-\(r\) factors to \(Q\). Ordered
factorization proves its surjectivity. The depth-\(s\) criterion
identifies \(\ker m\) with the tuples whose coordinates belong to the
corresponding depth-\(s\) factors. The product of the prescribed
homomorphisms therefore kills \(\ker m\). The proof descends this
product using `QuotientGroup.lift` and the isomorphism
`QuotientGroup.quotientKerEquivOfSurjective`, then composes the descended
map with \(J_r\to Q\).

A tuple with every coordinate but one equal to \(1\) gives the required
restriction at that coordinate. The generic cocharacter ensures that
every indivisible root occurs in the enumeration. Two homomorphisms
with the prescribed restrictions agree on each ordered product, which
gives uniqueness on \(J_r\).

The construction uses the group-side product in the proof of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 13.5.1 (printed p. 475, PDF p. 506). Proposition 7.3.12(5)
provides the indivisible-root block indexing, and Proposition 13.2.5(3)
and (4) give the factorization and commutator principles.
The retained book is `kaletha-prasad-2023-bruhat-tits-new-approach`
(SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
[Chapter 13](https://www.cambridge.org/core/books/abs/bruhattits-theory/moyprasad-filtrations/48C2789CD51566AA2D04AF720C2F168B)
