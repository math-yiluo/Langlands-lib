# Retaining a specified vector in ordinary descent

Arthur allows the full unipotent distribution spaces in *A stable trace
formula II. Global descent formulas*, §1, p. 16. This construction
applies the Jordan decomposition of pp. 11–16 to one invariant basis
vector \(e\), possibly nonorbital. It concerns the inner sums in (1.4)
and §2 (2.8), with the projection and coefficient recursion of *A stable
trace formula I. General expansions*, §2 (2.4)–(2.6) and §7 (7.1)–(7.4).

A `PointedBlock` gives a choice of bases for all the semisimple blocks
and a vector of the new basis in the part and semisimple class of \(e\).
Its linear form must equal the original one. The construction in
`ofMatch` uses ordinary `BlockInput` at a bounded lift, together with
one unipotent coordinate agreeing with \(e\) on tests with matching
germs. Indeed, test lifting identifies its transport with the original
form. The range of the installed block contains this transport.
`ofMatchData` builds the slice, and `ofMatch_endoscopic` computes its
inner sum on the chosen coordinate. The sum runs over distinct local
component translates, divided by the order of the quotient of rational
points of the full and connected centralizers in the quotient group.

## Transport of the calculation

Independence in a fixed part makes the label of a given form unique.
Thus the specified label is the orbital label of a given class exactly
when its new label is. Ellipticity is preserved. With elliptic inputs
the invariant coefficient is unchanged, by the orbital calculation on
the elliptic set and by vanishing elsewhere.

Suppose the raw family projects on every elliptic label over the
semisimple class of \(e\). This remains true after assembly. `relabel`
preserves the indices and masses of an expansion at the specified
label. The resulting function on rational classes therefore agrees
with the original one, including the zero extension off the elliptic
set.

`eq_term` assumes admissibility of \(e\), a bounded lift, adelic levels
hyperspecial outside \(S\) on its component, the character condition
outside \(S\), `DescendantLevelsStatement` and
`UnipotentRawProjectionStatement`. On the new basis take a system
slice with `ComparisonInputs` for the raw family. These include local
unipotent finiteness, representative ratios and ordinary raw descent.
The measured slice construction supplies complete rows, so the
invariant inner sum is the original raw fibre mass.

For noncentral semisimple part, `eq_orbit` also assumes
`DescendantDimensionStatement` and comparison on admissible extended
elliptic unipotent indices in strictly smaller problems. The coefficient
support theorem extends this comparison to every unipotent vector.
Consequently **every** endoscopic orbit value realizing the new label
is the same original mass. In particular the entire inner sum vanishes
if the original label is outside the elliptic set.
