# Restriction on the stable quotient

`FibreRestrictionStatement` is the implication used in
Mœglin–Waldspurger, volume I, III.2.4, pp. 326–327, after fixing the
measure coordinates. The field is non-archimedean local of characteristic
zero. Both `SourceSpace` objects have `StableSource` data, in particular
trivial character, coherent measures and finite transversals for regular
stable classes. The target twist is the identity.

The scheme chart identifies the source with the fibre of the ambient
group over a point of a torus quotient. It has the two-sided action
identity of III.2.3. `CompactInclusion` supplies the closed inclusion
on rational points, regularity of images, conjugation compatibility,
discriminant comparison and a common integration factor for the group
and full centralizers. Its point map must agree with the chart.
Equality of rational component indices is an explicit hypothesis for
the passage from full centralizers to the neutral centralizer convention.
In particular both indices are one when the two rational centralizers
coincide with their respective neutral subgroups.

Restriction of compact tests gives a map $P$ of invariant quotients.
The transpose takes each normalized orbital form to the ambient
orbital form at the corresponding point. The same assertion holds
for the stable rows, defined as sums with coefficient one over the
chosen transversals. There is no requirement on how representatives
are chosen in the two spaces. Consequently $P$ descends to the
quotients by the common kernels of the stable rows, giving the map
on $SI$ in these coordinates.

On distributions the transpose preserves geometric support in the
sense of `sourceGeom`, which uses a set contained in a finite union
of rational orbits. It carries the stable part `stableSourceGeom`
to the corresponding stable part in the ambient group.
