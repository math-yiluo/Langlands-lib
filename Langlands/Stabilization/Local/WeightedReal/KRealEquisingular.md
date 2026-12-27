# Equisingular distributions on a real K-Levi space

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.3, p. 475, define the geometric space for a semisimple
orbit and take the sum over equisingular orbits. V.1.10, p. 489, uses the
corresponding space on a real K-Levi with its dual Haar line. The
component calculation in V.1.12, pp. 490–491, uses extension of tests
by zero. `KRealEquisingularStatement` gives the decomposition of this
distribution space and its evaluation on such Levi tests.

## Components and supports

Let \(K\) be a real K-space, \(L\) a `KLeviSpace` in \(K\), and \(R\)
an `InducedSpace` for a choice of covers of its components, as in I.3.5
(1), pp. 64–65. `R.toKSpace` has index set `L.support`. Its component at
\(i\) is the Levi in the ambient component indexed by \(i\), with the
twist determined by its rational origin. Fix `KOrbital.Data` \(C\) for
this induced K-space. These data supply the analytic charts, orbital
integrals, characters and measure coordinates used by `KOrbital`.

`kEquiIndex` consists of pairs \((i,s)\) where \(s\) is semisimple in
the Levi component \(i\) and `realEquisingular` holds. This requires
equality of the neutral algebraic centralizers through the Levi inclusion
at every point of the rational orbit of \(s\), using the translated point
in the ambient chart. `kEquiOrbit` places that orbit in component \(i\)
of the disjoint union. Using all representatives allows repetitions of
an orbit.

Write \(D(O)\) for `KOrbital.geomOver` of a set \(O\) of semisimple
points. These are geometric distributions on the invariant quotient
supported over \(O\), meaning on the points with semisimple part in
\(O\). The space `kEquiGeom` is
\[
 D_{\mathrm{geom},\tilde G\text{-}\mathrm{équi}}
   =\sum_{(i,s)}D(\mathcal O_{i,s}).
\]
`kEquiPart` is the analogous sum \(D_i\) in the continuous dual of
the component quotient, using just the orbits of component \(i\).

## Haar coordinates and conclusion

The global sum lies in the geometric subspace. `kEquiCoordinates` contracts
the dual of the common Haar line using `distCoord`, then restricts the
resulting functional to each component by `KOrbital.dual`. This map is
injective with image exactly \(\prod_i D_i\). The product is finite.

For a measured distribution \(\delta\) in the sum and a measured Levi
test \(f_i\) in component \(i\), the evaluation identity is
\[
  \langle \delta,\operatorname{ext}_i f_i\rangle
    =(\texttt{kEquiCoordinates}\,\delta)_i
        (\texttt{kComponentTestCoord}\,f_i).
\]
Here `kExtendTest` extends by zero and carries the component Haar vector
to the common line using the inverse component isomorphism. Thus no
factor counting components enters the identity. This is the distribution
and test decomposition used for the equisingular domain. The comparison
of weighted endoscopic and invariant integrals in V.1.10 is separate.
