# Support and continuity of real regular evaluations

`realRegular` proves `RealRegularStatement`. This is the comparison of
regular indices with the semisimple support convention in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.1.3, pp. 474–475 and V.1.11, p. 489. The normalization is that of
`realSourceForm` with the full stabilizer, quotient measure and factor
\(\omega(x)\) of `SourceData`.

## Continuity on the invariant quotient

Pulled back along the quotient projection, the evaluation at a regular
index \(p\) is the compact orbital form `realSourceForm`. Apply
`RealInvariantQuotientStatement`, with `OrbitalDensityStatement` at every
index, to the empty family of height characters (\(n=0\)). The height map
then takes values in the one-point space \(\mathbb R^0\), so it is constant
and smooth. The first conclusion of that statement gives continuity of the
compact orbital form, and `ArchOrbital.continuous_iff` transfers it to the
quotient. The continuous functional with this underlying linear map is unique
by extensionality.

## Orbital support

`realRegular_supported`: let \(f\) be a test whose topological support is
disjoint from the rational twisted orbit of \(p\). Lift each point of the
quotient \(Z_p(\mathbb R)\backslash M(\mathbb R)\) to a representative
\(x\). If \(\omega\) is trivial on the stabilizer, the integrand is
\(\omega(x)f(x^{-1}p\beta(x))\), and \(f\) vanishes at the orbit point
\(x^{-1}p\beta(x)\). Otherwise the integrand is zero by definition of
`weightedOrbit`. The integral therefore vanishes.

## The semisimple class

`realOrbit_subset_classFibre`: every point of the orbit of \(p\) is
twisted semisimple, because `regularModel_conj` transports the regular
model of the centralizer, including its preserved Borel pair, to each
conjugate. The orbit point is its own semisimple part with unipotent part
\(1\), whose matrix in every representation is \(1\), so the difference
\(1-1=0\) is nilpotent. Hence the orbit lies in `realClassFibre β p`.

`realRegular_mem_geomAt` combines this with orbital support. The singleton
\(\{p\}\) is the finite supporting family required by
`realGeom`, and support in the orbit, a subset of the class fibre, gives
membership in `realGeomAt` at \(p\).

## The two inclusions

Both inclusions use the span criterion `Submodule.span_le`, so it suffices
to place each generating evaluation in the target.

* For an arbitrary set \(S\) of regular indices, membership in
  `realGeomAt` includes membership in `realGeom`.
* For `realAmbientRegular L`, the index \(p\) is strongly regular both in
  the Levi and, after the embedding \(p\mapsto m(p)z\), in the ambient
  twisted space. `realEquisingular_of_ambientRegular` in the module
  `RealRegularCentralizer` shows that \(p\) is then equisingular: the Levi
  centralizer and the ambient centralizer have the same identity component
  at every member of the orbit. So `realGeomAt` at \(p\) is one of the
  summands of the supremum `realEquisingularGeom`.
