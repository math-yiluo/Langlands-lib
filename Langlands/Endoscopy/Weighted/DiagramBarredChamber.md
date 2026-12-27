# Choosing the chamber on the neutral fixed torus

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
pp. 147–148, the original Borel determines the positive system on the
barred group. The construction below obtains the positivity needed for
the descended parabolic from the original based action and the fixed
torus. The root comparison is used in §5.3, pp. 150–151.

`IsAmbientChamber` requires a cocharacter of the diagram's fixed
torus whose image pairs with each ambient root as twice its height
and whose pairing with each simple root of the chosen centralizer
base is nonnegative. The equations see only the roots, so they allow
central summands.

`exists_ambient_chamber` first takes the sum of the original positive
coroots. A twist preserving the original base fixes that sum. The
image assertion for the integral cocharacters of the unramified
diagram lifts the sum to the fixed torus. Choose a base on which the
lift is dominant by applying the nonnegative coroot basis lemma of
`Langlands.LinearAlgebra.LeviCorootSpan` to the dual datum and
flipping back. This choice works even before regularity on the
centralizer roots has been established. The quasi-split comparison
of [DiagramBarredPinning](DiagramBarredPinning.md) provides a barred
pinning for this base.

For a Lie diagram using this comparison, `Barred.positive` uses the
signed centralizer root test to write each simple barred root as the
restriction of an original root. Transport the fixed cocharacter by
the inverse coweight equivalence. The based comparison and the
identity for `L.C.g` show that twice the height of this original root
is nonnegative. The height of a root is nonzero, so the root belongs
to the original positive cone.

`Barred.parabolicCover` obtains the signed test from the group-side
regularity condition `DiagramReferenceRegular` and the quotient map
identity. It combines this positivity with
[the geometric reflection lift](DiagramBarredReflection.md) and
[the folding computation](DiagramReflectionLift.md). Its inputs
include the original pinning with the specified root datum and
cocharacter chart, the based twist, the chosen chamber, the upper
simply connected cover with its based root comparison, and the
indivisibility and orbit lengths of the representatives in the table.
The resulting `DiagramParabolicCover` supplies the cover field for
[the compact alternatives](PinnedDiagramRoots.md).
