# Continuation of normalized intertwining integrals to unitary characters

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedUniformSelfIntertwinerExistence`
and does not prove it.

## Statement

For a `RationalBorelModel` `M` with a `RationalRootModel` for `R`, every unitary unramified
character \(\chi\) of the torus of `B` and every \(w\) in its stabilizer \(W_\chi\), there is an
equivariant endomorphism \(A\) of \(I(\chi)\) = `B.principalSeries χ` such that

- `IsUniformlyNormalizedSelfIntertwiner R χ w A` holds (see
  [UnramifiedUniformNormalization](UnramifiedUniformNormalization.md)): \(A\) is a normalized
  self-intertwiner in the sense of `IsNormalizedSelfIntertwiner`, and along every radial
  deformation \(\chi_s\) into the convergence cone, for every representative of \(w\) in the
  level \(K\) and every family of vectors \(f_s\in I(\chi_s)\) with the values of \(f\) on
  \(K\), the intertwining integrals converge absolutely for \(s>0\) and, divided by
  \(c_w(\chi_s)\), tend to the values of \(Af\) on \(K\);
- \(A\) fixes every standard spherical vector (`B.IsStandardSphericalVector χ`: fixed by \(K\)
  with value \(1\) at the identity).

## Sources

Keys, *Reducibility of unramified unitary principal series and class-1 representations*,
Math. Ann. 260 (1982), §2, printed p. 398: the intertwining operators \(A(w,\lambda)\) converge
in a domain and continue analytically, so that the normalized operators
\(\mathcal A(w,\lambda)=c_w(\lambda)^{-1}A(w,\lambda)\) are defined at every unitary
\(\lambda\). Being the value of an analytic continuation, \(\mathcal A(w,\lambda)\) is the
limit along every approach from the convergence cone. Casselman, *The unramified principal
series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), Theorem 3.1,
printed p. 397: in the convergence cone the intertwining integral sends the normalized
spherical vector to \(c_w(\chi)\) times the normalized spherical vector, so the normalized
operator fixes it; the conventions for the cone and for `RootData.c` follow this theorem.
