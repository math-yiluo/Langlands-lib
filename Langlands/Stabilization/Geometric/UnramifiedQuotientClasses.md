# Separating bounded classes on the central quotient

For the classes at the additional finite places in J. Arthur,
*A stable trace formula I. General expansions*, §2, p. 31, suppose the
central torus is exhibited as the kernel of a global central extension
$q:G\to Q$. Write $W$ for the added places.

`projectPoint` applies the local quotient maps on the corresponding
tuple of components. `quotientClass` selects the conjugacy class of
the image of a representative, retaining its component. By
`projectClass_eq_iff_mem_orbit` the preimage is exactly the given
class modulo the central torus. Thus the choice of representative
does not affect the resulting class, and distinct classes have
disjoint images.

The quotient classes are Borel. Each is the image of a continuous
conjugation map on a locally compact second countable group. Exhaust
the group by countably many compact sets and take their images.
The disjoint union of components is second countable since the
component index is finite. At finite places each component has a
clopen basis by total disconnectedness and local compactness. Its
inclusion is both open and closed, giving a clopen basis on the union.

`cut_mem` pulls a clopen set back along the continuous projection.
The indicator preserves the central character because the central
torus maps to the identity. It preserves local constancy and only
shrinks support. Hence these cuts preserve `finiteHecke`.

`independent_bounded` applies `OrbitalEvaluation.independent` on the
finite Hecke subspace and then lifts independence along restriction.
It requires the larger test space to contain this subspace. Each
orbital functional on the subspace is assumed nonzero and realized
by an integral supported over the indicated quotient class, with
the integrability and measurability specified by `OrbitalEvaluation`.
No closedness of an individual conjugacy class is needed.
