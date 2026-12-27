# Compact matching from the endoscopic root comparison

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.1–5.4,
pp. 147–154, separates the torsion part of a compact regular element
and uses an unramified diagram to compare the two centralizers.
`compact_of_comparison` applies this construction at a pinned regular
row, using comparison data on groups below the derived covers.

`DiagramOriginalPinning.Signed` tests the reference tori before any
cover is chosen. For each original root the character in the test
pairs with cocharacters by the sum over its twist orbit. The sign is
negative if its restriction to the fixed torus is twice another
restriction, and positive otherwise. The barred group must have
exactly the restricted roots whose orbit character takes the signed
value at the torsion coordinate. Every representative of the target
in the endoscopic reference torus must avoid the corresponding signed
values for characters pulling back to these orbit characters.

`GeometricTarget.RootComparison` takes the original geometric pinning,
bases on the two centralizers, the ambient chamber condition and the
barred pinning, the lower comparison of `DiagramBarredComparison` and
these signed tests. `RootComparison.covered` uses `Comparison.covers`
and `Comparison.rows`. The signed tests become `DiagramReferenceRegular`
by definition since the fixed inclusion, twist and reference torus
coordinates are the ones used to construct the Lie comparison.
`RootComparison.exists_matching` therefore gives a matching family
with the charts coming from those choices.

`compact_of_comparison` uses the pinning and root norms of the
reference, the row hypothesis, the torsion coordinates and matching
classes statements, and compactness. By `compact_diagram`, either
all three loci are empty with zero coefficient and transfer, or both
the original and torsion diagram loci are nonempty. In the second
case the theorem retains the ramified alternative. Only when that
alternative fails is a comparison required. Given existence of a
position, the hypothesis can choose a suitable position with its
comparison. The conclusion keeps that position, the comparison and
the matching family together with the equality of charts. The
product, restriction and fibre counts for this family are those
of `PinnedDiagramPairs`.
