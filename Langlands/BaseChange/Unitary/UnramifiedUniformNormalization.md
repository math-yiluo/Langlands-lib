# Self-intertwiners normalized along every radial deformation

This file defines the predicate
`Langlands.BaseChange.Unitary.PrincipalSeries.IsUniformlyNormalizedSelfIntertwiner`.

## Definition

Let \(\chi\) be an unramified character of the torus of `B`, \(w\) a Weyl element and \(A\) an
equivariant endomorphism of \(I(\chi)\) = `B.principalSeries χ`. The Library's
`IsNormalizedSelfIntertwiner R χ w A` (see
[SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)) asks for *one*
representative \(n\) of \(w\) in the level \(K\), *one* real functional \(\nu\) positive on all
coroots and, for each vector \(f\), *one* family \(f_s\in I(\chi_s)\) with the values of \(f\) on
\(K\), along which
\[
  c_w(\chi_s)^{-1}\int_{U_n} f_s(n^{-1}xk)\,dx \longrightarrow (Af)(k)\qquad (s\to0^+,\ k\in K).
\]
Here \(\chi_s\) = `T.radialTwist χ ν s` has \(|\chi_s(a_\alpha)|=e^{-s\nu(\alpha^\vee)}|\chi(a_\alpha)|\)
at the uniformizer point \(a_\alpha\) of a coroot, \(U_n\) = `B.intertwiningRadical n`
\(=U\cap n\bar U n^{-1}\) carries the Haar measure giving \(U_n\cap K\) volume one, and
\(c_w\) = `R.c` is Casselman's \(c\)-function.

`IsUniformlyNormalizedSelfIntertwiner R χ w A` asks for this normalization and, in addition, for
the same limit along *every* admissible choice: for every representative \(n\) of \(w\) in
\(K\), every real functional \(\nu\) with \(\nu(\alpha_i^\vee)>0\) for all coroots, every
vector \(f\) and every family \(f_s\) with \(f_s(k)=f(k)\) for all \(s\) and all \(k\in K\),
the integrals converge absolutely for \(s>0\) and the normalized integrals tend to \((Af)(k)\)
as \(s\to0^+\) for every \(k\in K\).

## Origin

Casselman's intertwining integral, divided by \(c_w\), continues analytically to the unitary
characters (Keys, *Reducibility of unramified unitary principal series and class-1
representations*, Math. Ann. 260 (1982), §2, printed p. 398). Its value \(\mathcal A(w,\chi)\)
at a unitary character is therefore the limit along every approach from the convergence cone,
whatever the representative in \(K\) (Casselman, *The unramified principal series of p-adic
groups I*, Compositio Math. 40 (1980), p. 391: representatives in \(K\) are determined up to
\(M\cap K\)). The predicate expresses this along the radial deformations
`TorusCoordinates.radialTwist` used by `IsNormalizedSelfIntertwiner`. It is the form in which
the statements
[UnramifiedUniformIntertwinerContinuation](UnramifiedUniformIntertwinerContinuation.md),
[UnramifiedUniformIntertwinerCocycle](UnramifiedUniformIntertwinerCocycle.md),
[UnramifiedUniformCommutingAlgebraSpan](UnramifiedUniformCommutingAlgebraSpan.md) and
[UnramifiedUniformRankOneScalarTest](UnramifiedUniformRankOneScalarTest.md) speak of the
operators \(\mathcal A(w,\chi)\).
