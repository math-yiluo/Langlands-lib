# Brauer reciprocity for signs

Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983),
pp. 291–292, defines the invariant of a connected reductive group as a
Brauer class killed by two. The proposition on p. 297 applies reciprocity
to that class. `BrauerSignStatement` isolates the number field calculation
for any such class in degree two Galois cohomology with multiplicative
coefficients.

The sign of a zero local class is $+1$ and that of a nonzero class killed
by two is $-1$. These correspond to invariant $0$ and $1/2$ modulo the
integers. `brauerSign` is defined on the whole coefficient type for ease
of use, with this interpretation on two-torsion only. We use `PlaceEmbeddings`
to localize and include all infinite places, so a complex place contributes
the sign of the zero class. The conclusion gives finite support at the
finite places and total product one. Identifying the localized classes with
the invariants of local centralizers requires a separate comparison.
