# Real descent of a Cartan reflection representative

The fixed points of coefficient conjugation in the complexified algebra are the image of the real algebra. In a complexified real basis, each fixed coordinate is the complexification of its real part. Applying this to a fixed unit and its inverse produces the real unit `realUnitOfConjugationFixed`.

For a compact Cartan in the identity component of the zero Levi, `hasReflectionLatticeObstruction_of_not_isRealizedReflection` uses a normalized noncompact imaginary root plane and the monomial coordinates of the complex Levi Cartan centralizer. If \(S\) is the conjugation matrix and \(a\) is the coroot vector, conjugation of the coroot at the real scalar \(2\) gives \(Sa=-a\).

The complex half-turn \(n\) acts by the root reflection and satisfies \(n^{-1}\overline n=C((-1)^a)\), where \(C\) is the monomial coordinate map. If \(a=k-Sk\), then \(nC((-1)^k)\) is fixed by conjugation and has the same action on the Cartan as \(n\). It descends to an element of the full real Levi. Its split factor acts trivially on the Cartan, so its zero Levi factor realizes the reflection. Nonrealization thus excludes \(a\) from \((1-S)\mathbb Z^r\). The logarithmic chart in `ReflectionTorusCoordinates` supplies the resulting lattice obstruction of the form used in Shelstad (1983), §3.7, (3.7.5).
