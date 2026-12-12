# The rank-one scalar test for uniformly normalized self-intertwiners

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedUniformRankOneScalarTest`
and does not prove it.

## Statement

For a `RationalBorelModel` `M` with a `RationalRootModel` for `R`, a unitary unramified
character \(\chi\) and an index \(i\) of a positive nonmultipliable root whose reflection
`R.reflection i` lies in the stabilizer \(W_\chi\): a self-intertwiner \(A\) of \(I(\chi)\)
normalized along every admissible deformation for that reflection
(`IsUniformlyNormalizedSelfIntertwiner`, see
[UnramifiedUniformNormalization](UnramifiedUniformNormalization.md)) is a scalar multiple of
the identity exactly when `RankOneScalar R χ i` holds. With \(z\) = `R.z χ i`, the value of
\(\chi\) at the uniformizer point of the coroot `R.coroot i`, the test reads \(z=1\) in a
reduced direction and \(z=\pm1\) in a multipliable direction (see
[SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)).

## Source

Keys, *Reducibility of unramified unitary principal series and class-1 representations*,
Math. Ann. 260 (1982), §2, printed p. 399, defines
\(A'=\{\alpha : \mathcal A(w_\alpha,\lambda)\text{ is scalar}\}\), and §3, printed p. 399,
gives \(A'=\{\alpha : \lambda(t_\alpha)=1\text{ if }q_{\alpha/2}=1,\ \lambda(t_\alpha)=\pm1
\text{ if }q_{\alpha/2}\ne1\}\). The parameter \(\lambda(t_\alpha)\) is the value of the
character at the rank-one translation, which is `RootData.z`, and \(q_{\alpha/2}\ne1\) is the
multipliable case.
