# Lattice tests on the two stable factors

`FactorCosetsStatement` gives a sufficient criterion for the finite
lattice tests used in `FactorCalibrationStatement`. It is a derived
step in the Fourier transfer argument of AGIKMS, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*, Appendix D.3,
pp. 184–185.

Let \(K\) be an algebraic closure of a nonarchimedean local field \(F\)
of characteristic zero. Use affine group schemes \(G,H,L,R\) locally
of finite type over \(F\) and kernels \(P,Q,A,B\) for the same unitary
additive character. Assume `OrdinaryIntegrals` for the datum \(D\),
kernels \(P,Q\), measured parameter space, row map and invariant. This
includes both ordinary and identity kernel comparisons, disintegration,
bounds, and finiteness. Assume convergence of regular orbital integrals
for \(A,B\). Require a continuous linear identification of the Lie
algebra of \(H\) with the product for \(L,R\) which respects the pairings.
For every ordinary row assume `ClassProduct`, including compatibility
of the bracket, orbits, stable classes and quotient measures.

Enlarge each ordinary index by an independent choice of finite rational
orbit representatives in each projected stable class. All points in
the three resulting rows are regular. Form the measured rows \(X,Y,Z\)
using `KernelRows.rows`, with the given transfer weights on the source
and unit weights on the factors before discriminant normalization.

* Equality of \(X_i(f)\) with \((Y_i\otimes Z_i)(g)\) at every enlarged
  index is equivalent to ordinary matching of \(f\) with the pullback
  of \(g\) along the Lie algebra identification.
* For each source lattice coset there is a fixed finite list of target
  rectangles. On any finite set of rows, the source volumes are linear
  combinations of the products of the two target volumes on that list.
  The coefficients may depend on the finite set of rows.
* For a fixed row and finite lists of source cosets and target rectangles,
  one finitely supported combination of rows recovers both the source
  Gauss values multiplied by \(P.\mathrm{gamma}/Q.\mathrm{gamma}\) and
  the products of the two target Gauss values from the corresponding
  volumes. The Gauss values use the three self-dual measures and the
  bicharacters from the given pairings.

Identifying this scalar with the inverse of the normalization at a
pinned pair is a separate sign calculation.
