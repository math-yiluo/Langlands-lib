# The relative Galois action in a tower of building base changes

For a tower `F → U → L` of fields and a group `G` over `F`, the tower base-change
isomorphism carries extension of rational points from `G_U(U)` to the relative
extension on the direct base changes. It also intertwines the `U`-Galois conjugation
on `(G_U)_L(L)` with conjugation by the same automorphism regarded over `F` on
`G_L(L)`. Both identities follow by projecting to the original coefficient points,
where extension and conjugation commute with successive coefficient projection.

`KPBuildingAssignment.towerBuildingComparison` applies the comparison of
valuation buildings along a same-field group isomorphism to this base-change
isomorphism over `L`. `relativeGaloisBuildingAction` restricts the given action
via restriction of scalars on field automorphisms and transports the permutations
back along the building comparison. Each permutation and its chart description
are obtained by composing building isomorphisms. The conjugation identity on
rational points gives the semilinearity of the transported action.

This realizes the restriction of the given Galois building action to the upper
extension of the tower in the proof of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Theorem 12.9.2, printed pp. 463–464.
