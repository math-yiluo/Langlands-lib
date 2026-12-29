# Intrinsic units of the kernel torus and stable splitting

This is the arithmetic input to the stable class bound for Arthur, *A stable trace formula II. Global descent formulas*, §6, pp. 73–75, (6.2). The application concerns the central extension used to count classes in the base group.

For an induced torus $Z$ over a number field, `torusUnits S` is the subgroup of rational points lying in some compact subgroup at each place outside $S$. Compact containment is preserved by inversion and by products of commuting elements. `BoundedOutside.map_points` transports this condition along a group scheme morphism by taking the images of the compact subgroups.

`fg_torusUnits` chooses a Weil decomposition of the induced torus. Rational points inject into the product-of-fields model through the resulting isomorphism, and the image of the unit subgroup remains bounded away from $S$. The finite generation theorem `InducedClassNumber.fg_of_bounded` for this model now applies.

For a central quotient with induced kernel, suppose $S$ contains the infinite places and the levels are hyperspecial elsewhere. Then `centralUnits_eq_torusUnits` identifies the subgroup defined by those levels with the intrinsic unit subgroup. Indeed, membership in the levels is equivalent to boundedness of the image by centrality and maximal compactness. Boundedness passes back along the closed embedding of the torus. This proves finite generation of the central units.

Consequently `CentralQuotient.finite_stableClasses` bounds the stable classes in any set of rational points with finite geometric image and bounded semisimple lifts, assuming the derived group upstairs is simply connected and the stated level conditions. The argument applies `finite_stableClasses_of_lifts` with the finite generation result just proved.
