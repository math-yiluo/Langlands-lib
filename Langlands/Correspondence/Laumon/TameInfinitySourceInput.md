# The inverted Kummer input on the affine source line

On the punctured affine source line with coordinate `x = 1/t`, the source Kummer line of `t` is
the inverse image of the Kummer line under `gmCoordinateInversion`. This inverse image is locally
free, so its adic sheaf `tameInfinityInverseKummerLisse` is lisse.
`tameInfinitySourceInput` is its extension by zero to the affine source line, built with
`zeroExtendedLisse`, as a bounded constructible complex concentrated in degree zero.
The instances `tameInfinitySourceOpen_locallyOfFiniteType`, `tameInfinitySourceOpen_quasiCompact`
and `tameInfinitySourceOpen_isSeparated` record that the punctured line, as an open of the affine
source line, is of finite type and separated over the base field. These are the finiteness
hypotheses of `zeroExtendedLisse`.

`isAdicLisseSheaf_tameInfinitySourceInput` states that the cohomology sheaves of the input are
lisse on the punctured line. It is the case of this input of
`isAdicLisseSheaf_zeroExtendedLisseCohomology_restriction` from the module
`CohomologySheafRestriction`: restriction to the open is exact, and the extension by zero
restricts to the lisse sheaf itself.

`tameInfinitySourceInputRestrictionIso` identifies the restriction of the input to the punctured
line with the derived inverse image of the Kummer line under inversion. It composes the
compatibility of bounded constructible and derived inverse image, the restriction isomorphism
`zeroExtendedLisseRestrictionIso` of the extension by zero, the counit of the equivalence between
adic and condensed sheaves, and the compatibility of derived inverse image with a module in
degree zero.

This input expresses the source Kummer factor in the affine coordinate `x` of Laumon's tame
calculation, Laumon 1987, (2.5.3.1)–(2.5.3.2), printed pp. 165–167.
