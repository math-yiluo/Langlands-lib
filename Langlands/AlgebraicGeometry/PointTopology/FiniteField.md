# Geometric points over a finite field

Let \(k\) be a finite field, \(X\) a scheme over \(k\), and
\(\tau\) the action on \(X(\bar k)\) of the inverse of the
\(|k|\)-power automorphism of \(\bar k\). In the namespace
`Langlands.AlgebraicGeometry.PointTopology`, `RingPoint.coefficientEquiv`
acts by precomposition with the map of spectra given by a coefficient
automorphism. Taking `FiniteField.geometricFrobenius` gives \(\tau\).

`FiniteFieldPointStatement` has three conclusions with successively
stronger hypotheses.

* A geometric point \(x\) is fixed by \(\tau\) if and only if exactly
  one point of \(X(k)\) extends to \(x\).
* If \(X\) is locally of finite type, every geometric point has an
  open stabilizer in the Krull topology on \(\operatorname{Gal}(\bar k/k)\)
  and is fixed by some positive power of \(\tau\).
* If \(X\) is also quasi-compact over \(k\), \(X(k)\) is finite and
  the set of fixed points of \(\tau^n\) is finite for each \(n>0\).

The fixed-point description and the period are used in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§8.1.2–4 and 8.1.11,
pp. 136–137 and 139. The open stabilizer expresses finite field of
definition in a form suitable for discrete Galois modules. In an affine
neighborhood, finitely many coordinates of a point of a locally finite
type scheme generate a finite extension. For the last assertion the
identity automorphism is the finite-order case of
`AlgebraicGeometry.ProEtale.CondensedRing.finite_frobeniusFixedPoints_of_pow_eq_refl`
in `WeilConjectures.TraceFormula.FrobeniusFixedPointsFinite`.
The statement requires no separatedness hypothesis. This file defines
the coefficient equivalence and states the results without proving them.
