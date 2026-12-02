# Finite-level orthogonality for toric Néron points

`strictHenselianFiniteToricWeilOrthogonality` proves
`StrictHenselianFiniteToricWeilOrthogonalityStatement`. This is the finite-level
form of the inclusion (2.4.6) in Grothendieck, *Modèles de Néron et monodromie*,
SGA 7 I, Exposé IX, 2.4 a), for the Weil pairing along the Mumford homomorphism
in 2.5. The proof uses the comparison of the two multiplication pullbacks of
the Poincaré line bundle along that homomorphism.

The relative identity component of the smooth Néron group is a smooth open
subgroup with geometrically connected fibres. It is separated because the
ambient group is separated. The ambient group is quasi-compact and locally of
finite type over the noetherian trait, so its underlying space is noetherian.
The open subgroup is consequently quasi-compact.

Formation of the relative identity component commutes with base change. On the
geometric special fibre the torus factors through the component by geometric
connectedness, and the second section reduces into the component by the
rational identity-kernel hypothesis. A section whose reduction has such a
factorization has its closed point in the open subgroup, which gives a lift of
the entire section over the local base. Cancellation through the monomorphisms
gives the torsion relations on the lifted sections and shows that the torus point is also killed by
multiplication by the given level.

Over the fraction field, the abelian scheme is geometrically connected, so the
identity component identifies with the whole generic fibre. Naturality of
restriction of sections identifies the generic fibres of the lifted sections
with the points used in the statement. The result then follows from
`finiteWeilLevel_eq_zero_of_toric_specialization`. That theorem identifies the
integral comparison scalar on the generic fibre with the intrinsic finite Weil
pairing and computes its geometric special value using a split-torus chart.
