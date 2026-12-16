# Globalization in the coordinates of the trace comparison

`Langlands.KazhdanPatterson.kpGlobalizeComponents` proves
`KPGlobalizeComponentsStatement`. Fix trace cover data over a number field $K$
with compact additive adele quotient, and topological field isomorphisms
from the finite completions to the completions for the corresponding absolute
values. Prescribe a `KPTraceCoverData.Component` at each member of an injectively
indexed finite family of finite places, with a supercuspidal representation at
one or more of them.

There is a cuspidal realization with unitary central character trivial on the
positive split centre, and with a nonzero local integral invariant vector at
each remaining finite place. The prescribed places have models satisfying
`KPTraceCoverData.RealizedTwist`. Each is an unramified unitary determinant
twist of its prescription, is irreducible, admissible and square-integrable,
and remains supercuspidal if the prescription is. Its central character is
$z\mapsto \chi(z^{r+1})\omega(z)$, where $r+1$ is the matrix size and
$\chi$ is the twisting character. It kills the $n$th roots of unity. After
entrywise transport back to the finite completion the model occurs as a
local component in the sense of `IsCuspidalRealizationLocalComponent`.

The construction is derived from `kpSimultaneousGlobalization`. Pull back each
prescription along `GeneralLinear.fieldEquiv`. The theorems on composition
with a continuous group isomorphism preserve irreducibility and square-integrability,
and `isSupercuspidal_comp_fieldEquiv` preserves supercuspidality. Apply the
simultaneous globalization theorem, then pull its characters back along the
inverse field isomorphisms. The valuation-one sphere is open and contains
all roots of unity. This supplies the open kernel and torsion conditions of
`KPTracePlace.TwistedModel`.

Take the actual twists as the smooth models. Unitary twisting preserves
square-integrability modulo the centre. The determinant kernel condition
preserves supercuspidality. The identity for the determinant under an entrywise
map identifies the pullback of each twist with the representation in the
globalization theorem. Compose its equivalence to the presented factor with
the inclusion into the full realization. This injective map has nonzero image,
so irreducibility of the realization makes the isotypic part the entire space.
Finally, evaluating the determinant on a scalar gives the formula above.
