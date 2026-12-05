# Representative squares for the depth group and Lie quotient

`MoyPrasadHom.mapPoints` restricts a point homomorphism `f` that maps the
depth subgroup `J` into `J'` to a homomorphism `J →* J'`.
`MoyPrasadHom.mapLieQuotient` is the map of additive quotients
`Lr / Ls → Lr' / Ls'` induced by an additive map `d` that maps `Lr` into
`Lr'` and `Ls` into `Ls'`; `MoyPrasadHom.mapLieQuotient_mk` computes it on
the class of a representative.

`MoyPrasadHom.commutes_iff_comp_eq` expresses `MoyPrasadHom.Commutes` as
an equality of homomorphisms when the given maps preserve the depth
subgroup and the two Lie lattices. The two composites use the restricted
point map and the map of additive quotients induced by the Lie map.
The proof chooses a representative of each value of the source
homomorphism in one direction. In the converse it evaluates the composite
equality and substitutes the given representative.

This reformulation of the representative condition in
`KPMoyPrasadCongruenceHom` permits checking the square on generators of
the depth subgroup, as needed for the product comparison in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §13.5.
