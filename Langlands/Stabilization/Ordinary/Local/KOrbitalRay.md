# Continuous Taylor coefficients from one side

Consider the invariant orbital quotient \(I(C)\) of a real \(K\)-space
with finite-dimensional chart models. Suppose \(a_t\) is a family of
continuous complex linear functionals on it. For each \(f\in I(C)\) let
\(F_f\) be smooth at \(0\) and equal to \(a_t(f)\) for all sufficiently
small positive \(t\). This condition is imposed separately for each
test. There is no requirement of linearity in the choice of \(F_f\).

`KOrbitalRayStatement` asserts that there is a unique sequence of
continuous complex linear functionals with
\[
  D_n(f) = \mathrm{RayJet.coeff}(F_f,n)=\frac{F_f^{(n)}(0)}{n!}.
\]
Suppose the components over \(O\) have orbit representatives as in
`OrbitRepresentatives`. If \(a_t\) vanishes for small positive \(t\) on
the projection of each test supported away from `locus O`, each \(D_n\)
belongs to `geomOver C O`.

In particular, for a path of strongly regular indices, smooth extensions
of the individual orbital evaluations on the right give an
`ArchOrbital.Ray` with exactly that path and those extensions.
Continuity of the coefficients on raw tests follows from these assumptions.

This is a one-sided variant of the limit argument for
`KOrbitalDerivativesStatement`, using Taylor remainders as in `RayJet.leading`.
It supplies a way of constructing inputs to the geometric evaluations
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.11, pp. 489–490, (2) and (4). Smooth extension of
the regular values is a hypothesis. The statement makes no assertion
that every singular distribution is a coefficient of one path.
