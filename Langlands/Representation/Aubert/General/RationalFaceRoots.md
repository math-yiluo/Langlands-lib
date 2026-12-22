# Intrinsic standard Levi terms in ambient coordinates

Let $K$ be a subset of the simple relative roots for a generic cocharacter $\nu$. For the standard Levi scheme $M_K$ the same split torus and $\nu$ give simple roots precisely the characters in $K$. The equivalence `faceLeviRootEquiv` identifies the intrinsic type of simple roots with the subtype $K$ by this equality.

For an intrinsic subset $I$, write $J$ for the image in the ambient roots. The lemma `faceLevi_mem` says that a rational point of $M_K$ belongs to its standard parabolic for $I$ exactly when its image under `leviRationalPointHomeomorph` belongs to the ambient parabolic for $J$. The same assertion holds for the unipotent radicals.

These are coordinates for the normalized induction and Jacquet terms of the Levi in AGIKMS, Appendix B.1–B.2. Both calculations use `standardLeviStandardFamilies` with the dynamic Lie and standard cocharacter results. The first uses its equality of simple roots. For the second, `rootSet_leviIndex_map_leviSimpleRootEquivOfEq` identifies the two character sets, so the comap formulas there give the assertions directly on points.
