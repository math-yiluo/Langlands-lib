# Conull regular locus of a local division algebra

For a central division algebra over a characteristic-zero nonarchimedean local field,
`divisionRegularOpenConull` proves that the regular units form an open set of full
measure for Borel Haar measure. `divisionRegularQuotientOpenConull` gives the
corresponding result on `Dˣ/Z(Dˣ)`, with regularity defined using any representative.
These support the elliptic pairing of Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques*, §A.3.h.

The proof substitutes the coordinates of `X · 1 − a` into the reduced norm polynomial
to obtain the reduced characteristic polynomial with polynomial coefficients in the coordinates
of `a`. Its resultant with its derivative vanishes exactly when the reduced characteristic
polynomial fails to be separable. The existence of regular units makes this coordinate
resultant nonzero. Its zero locus is closed and additive Haar null in basis coordinates
by `Langlands.Analysis.ae_eval_ne_zero`. The open embedding of units and
`Langlands.Analysis.measure_preimage_unitsVal_eq_zero` give the claim for multiplicative Haar measure.

The centre consists of scalar units, and multiplying by a nonzero scalar preserves
separability. The quotient map is open, and the inverse image of the complement of the
regular image is the null set of nonregular units. For the nullity on the quotient,
right translations pull the null inverse image back to null sets on the unit group.
Fubini gives a left translate of the quotient set of measure zero, so left invariance gives
measure zero for the set itself.
