# Formal degrees on the central quotient of the covered general linear group

`kpCentralFormalDegree` selects a positive formal degree for an
irreducible representation of the cover that is square-integrable for the
specified Haar measure on the quotient by its actual center.

The proof uses the Schur orthogonality relations for square-integrable
representations modulo a central subgroup, as in Waldspurger,
*La formule de Plancherel pour les groupes p-adiques*, III.1 (3).
`kpCover_modularCharacter` and `Haar.centralQuotient_isMulRightInvariant`
give right invariance of the quotient measure. Second countability gives
regularity, and the compact open subgroups of the cover are cofinal among
its open subgroups. The abstract Schur relations with the full center as
the central subgroup provide `BaseChange.IsCentralFormalDegree`.
