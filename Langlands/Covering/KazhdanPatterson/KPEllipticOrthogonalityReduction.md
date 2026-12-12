# The torus integrands in covered elliptic orthogonality

`ellipticTorusCharacterProducts` collects the quotient integrands
`ellipticTorusCharacterProduct` over the elliptic tori in a set `S`.
Each component has the quotient of the preimage of its torus by the ambient
center as its domain.

The theorem `kpEllipticTorusClauses_of_characterLocalIntegrability` derives the
finite collection of elliptic tori, the good-regular character product on each
lifted torus quotient, and its Haar integrability from
`KPCharacterLocalIntegrabilityStatement`. These are the torus clauses in the
elliptic inner product of Flicker and Kazhdan, *Metaplectic correspondence*,
§24. The local bounds are the regular discriminant bounds from Li,
*La formule des traces pour les revêtements de groupes réductifs connexes II*,
Théorème 4.3.2 and Corollaire 4.3.3.

The proof uses uniqueness of `HasCharacterValue` to transfer the bounds from
the character functions supplied by the local theorem to the given values
on the regular elliptic set. It then applies
`finite_elliptic_torus_representatives`,
`ellipticTorusCharacterProduct_mk_good_regular`, and
`integrable_ellipticTorusCharacterProduct_of_local_bounds` to the explicit
quotient products.
