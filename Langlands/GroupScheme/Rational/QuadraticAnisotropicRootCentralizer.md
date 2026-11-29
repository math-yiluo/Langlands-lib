# The descended centralizer of an opposite root pair

`galoisTransport_cocharacter_centralizer` identifies Galois transport of
a cocharacter centralizer with the centralizer for the transported
cocharacter. The quadratic involution takes the cocharacter to its
negative, which has the same centralizer.
`exists_descent_cocharacter_centralizer` uses this invariance to descend
the represented centralizer to an affine closed subgroup.

`exists_cocharacter_roots_eq_pair` chooses a cocharacter of a split maximal torus
on which exactly a specified root and its opposite vanish. The pairing of the
root with its coroot is two. The generic cocharacter construction in
`RootOrthogonalCentralizer` gives an integral dependence between the specified
root and every root vanishing on the chosen cocharacter. Reducedness forces
each such root to be one of the opposite pair.

`exists_rootCentralizer_derived` applies the quadratic descent of cocharacter
centralizers and takes the represented derived subgroup over the ground field.
After extension to the splitting field, the centralizer is also the centralizer
of the closed split torus image of the chosen cocharacter. The derived subgroup
commutes with field extension. The theorem on derived subgroups of split-torus
centralizers then gives simple connectedness over the splitting field, which
descends to the ground field. The split maximal torus factors through the
centralizer over the splitting field, where its roots are exactly the chosen pair.

`exists_splitMaximalTorus_roots_eq_pair_derived` intersects the split maximal
torus with the derived group. The intersection is a maximal torus of the derived
group. As a closed subgroup of a split torus it is diagonalizable over the
splitting field. Its character group is free because it becomes a split torus
over an extension, so the intersection is already split. A central complement
to the intersection in the original torus supplies the comparison of the two
root sets. Restriction is bijective on roots and commutes with negation, so the
derived group also has an opposite pair of roots.

`exists_coroot_factor_of_mem_subgroup_roots` compares the coroot of the
centralizer with the ambient coroot for the same root and split maximal torus.
The centralizer coroot lies in the derived subgroup by the split-torus
commutator formula. `exists_factor_coroot_component` then factors the
base-changed endomorphism through the coroot and the derived subgroup.
Faithfully flat reflection of containment in a closed subgroup gives the
factorization over the ground field.

This is the cocharacter construction of the reductive centralizer with the two
roots described by Borel, *Linear Algebraic Groups*, second enlarged edition
(1991), Theorem 13.18 (4). Its descended derived subgroup is the quadratic
counterpart of the root-orbit subgroup in the proof of Platonov–Rapinchuk,
*Algebraic Groups and Number Theory* (1994), Proposition 6.25.

- `borel-1991-linear-algebraic-groups-second`, SHA-256
  `7c62e6b8fdb26c0490a3cce4afbd8c9d0c02fb90a1f03e21699bd21ecdfca16e`,
  Theorem 13.18 (3)–(4), printed p. 176 (PDF p. 187).
- `platonov-rapinchuk-1994-algebraic-groups-number-theory`, SHA-256
  `c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`,
  proof of Proposition 6.25, printed p. 394 (PDF p. 404).
