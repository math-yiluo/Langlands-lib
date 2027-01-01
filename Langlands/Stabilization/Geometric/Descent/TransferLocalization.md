# Localizing the test for the transfer rows

James Arthur, *A stable trace formula II. Global descent formulas*, §4,
Lemma 4.2, pp. 55–56 compares the two extended factors by descent of
regular orbital integrals. The regular calculation for one ordinary
semisimple class needs tests localized at that class. Selection at the
level of geometric parts alone can leave other ordinary classes in the
same part. This module supplies a conditional localization step for
`TransferProbes`.

`Localizes` specifies the local test input for a region $\Omega$. Every
admissible test must have an admissible representative of its ordinary
regular germ supported in $\Omega$, with support disjoint from all orbits
over a prescribed finite list of other ordinary semisimple classes. This
is a hypothesis on the test space. The module does not assert that any
given region admits this operation.

For trivial rational component group and the ordinary Jordan basis
hypothesis, `range_adjoin` identifies all indices of the ordinary class
with the image of `adjoin`. Equality of the semisimple classes forces
equality of the geometric parts, and the map of unipotent labels onto
this block is surjective. `local_isolates` starts with finite separation
by elliptic local variation and applies `Localizes` to the semisimple
classes in the finite set. On the selected class, the evaluations agree
because they are transported from the same regular germ. On any other
class in the list, the support bound `DistributionBasis.supported` gives
vanishing, including for nonorbital coordinates.

`local_pair` applies this to the ambient row support together with the
adjoined indices of the second row on the chosen component. The latter
row must have unipotent support. A descendant test on that component
with matching ordinary germ recovers its row entry, since the remaining
unipotent evaluations vanish by component support. The ambient test
simultaneously recovers the ambient entry and has support in $\Omega$.
