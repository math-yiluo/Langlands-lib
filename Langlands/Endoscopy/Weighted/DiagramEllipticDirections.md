# Fixed central directions on the elliptic covering Levi

These two consequences of ellipticity and the geometry of induced groups
relate integral character coordinates of the diagram to the real spaces
used to specify Levis. They are useful for checking which coroots occur
in the barred Levi in the descent of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4.

`DiagramInnerData.direction` pulls a real additive function on the barred
cocharacter lattice back to the inner form via the inverse lattice
identification. `DiagramForwardEllipticFace.direction_zero` assumes that
the function is invariant under the barred star action and kills the barred
coroots. Then its pullback kills each coroot of the elliptic Levi.

Indeed, a nonzero value can be detected by an integral functional on the
image of the given function, since that image is finitely generated and
torsion free. The perfect pairing realizes the composite as a character.
Invariance and vanishing on coroots put it in the fixed dual centre.
Ellipticity therefore puts its inverse image in the fixed dual centre of
the Levi. Pairing with the chosen coroot contradicts detection.

`EllipticRootFamily.direction_mem_induced` first projects a direction of
the selected Levi space to the original barred fixed centre, using both
restriction maps of `rootFamilyGeometry`. The original fixed centre is
contained in the comparison subgroup. For ordinary induction,
`ellipticLiftCenters` places that subgroup in the induced fixed centre at
the projected lift, so monotonicity gives the desired direction there.
