# Invariant form coordinates at a real Cartan wall

The fixed Lie algebra at a single real root wall has coordinates
\((Z,u,v,y)\mapsto Z+uE+vF+yH_\alpha\). Here `rankOneRootKernel α` is the
common Cartan kernel \(\operatorname{Re}\alpha=0\) and the other
coordinates are those of the split root triple.

The root bracket formulas and commutativity of the Cartan show that
the image of the kernel commutes with the fixed Lie algebra.
An invariant symmetric form \(B\) pairs that image to zero with
\(E,F,H_\alpha\), since each triple vector is a bracket of two triple
vectors up to a nonzero scalar. The `Sl2InvariantFormCoordinates` calculation
then gives the pairing in `rankOneWallCoordinateMap_pairing` as
\[
  B(Z,W)+B(E,F)(uv'+vu'+2yy').
\]
If \(B\) is nondegenerate then \(B(E,F)\ne0\), since \(E\) would otherwise
pair to zero with every coordinate vector. Pairing with the triple then
recovers \(u,v,y\) uniquely, and the inclusion of the Cartan kernel
recovers \(Z\). This gives `rankOneWallCoordinateEquiv`, whose
surjectivity is the fixed-space calculation in `RealCartanRankOneFixed`.

The invariant form is kept as a parameter so the coordinates apply to
the restriction of the form used for the quadratic central operator.
