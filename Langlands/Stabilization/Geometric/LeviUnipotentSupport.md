# Unipotent support under Levi induction

Arthur, *A stable trace formula. I*, §1, pp. 16–19 and 22–23, pairs induced
distributions with tests via the constant term in (1.7). The unipotent
terms enter the geometric expansion in §2, pp. 30–34. The following is a
derived support result for this pairing.

`LeviUnipotentSupportStatement` assumes the radical product, constant term
support and incidence statements. For each component and each Levi point
unipotent at every place, **every** point of the constant term kernel is
locally unipotent. This includes the radical translation and conjugation
by the compact factor.

For the second assertion, assume `UnipotentRadicalCellsStatement` and
write $h$ for this input. Fix a set $s$ of global source indices. Let $C$
be a complex linear map of tests satisfying `D.RepresentsOn h s C`.
For each target test $f$, the function $C f$ agrees with the normalized
average at each source index in $s$ and vanishes on every local source
component with no lift in $s$. Assume also that the target has unipotent
representatives as in `UnipotentRepresentatives` and that all target tests
are smooth with compact support modulo the center.

Take any index of the source unipotent basis,
including nonorbital indices. Its semisimple class is that of the identity
in a component indexed by some global $i$. The induced linear form is
`SupportedOver` the identity class of the corresponding target component.
In other words, it vanishes on tests whose support misses a fixed finite
union of orbits above that class. Whenever an evaluation is nonzero, $i$
belongs to the chosen set, and there is a locally unipotent point of the
constant term support on component $i$ whose kernel image for some radical
and compact variables lies in the target test support.

The finite support condition alone does not assert membership in the
specified target distribution subspace or give its basis coefficients.
