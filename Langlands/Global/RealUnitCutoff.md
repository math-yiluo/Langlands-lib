# Cutoffs on the units of a real algebra

Let the algebra be normed and finite dimensional over the reals. The scalar shifts of an element that fail to be units belong to the spectrum of left multiplication by its negative. This spectrum is finite, so the exceptional shifts have Lebesgue measure zero.

`ae_unit_of_scalar_translations` applies to a measurable algebra-valued coordinate on an additive group with an s-finite left invariant measure. Suppose every scalar shift of the coordinate can be realized by translating the source. Fubini gives a shift for which the translated coordinate is a unit almost everywhere. Translation invariance removes this shift.

`unitCutoff` truncates the affine function of distance to the nonunits given by n times the distance minus one to the interval [0,1]. Its closed support consists only of units, and it is eventually one at each unit since the unit locus is open. The sequence starts at zero. When the nonunit set is empty the cutoff is the constant minimum of n and one.
