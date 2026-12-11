# The rank-one scalar test for normalized self-intertwiners

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedRankOneScalarTest`
and does not prove it.

## Statement

For a `RationalBorelModel` with a `RationalRootModel` for `R`, every unitary unramified
character \(\chi\), and every index \(i\) of a positive nonmultipliable root whose reflection
lies in the stabilizer \(W_\chi\): a normalized self-intertwiner \(A\) of \(I(\chi)\) for that
reflection is a scalar multiple of the identity exactly when `RankOneScalar R χ i` holds. With
\(z\) the rank-one parameter `RootData.z`, the value of \(\chi\) at the uniformizer point of
the coroot `R.coroot i`, the test reads \(z=1\) in a
reduced direction and \(z=\pm1\) in a multipliable direction (see
[SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)).

## Source

Keys, *Reducibility of unramified unitary principal series and class-1 representations*,
Math. Ann. 260 (1982), §2, p. 399, defines \(A'=\{\alpha : \mathcal A(w_\alpha,\lambda)\text{ is
scalar}\}\), and §3, p. 399, computes it from the rank-one calculations:
\(A'=\{\alpha : \lambda(t_\alpha)=1\text{ if }q_{\alpha/2}=1,\ \lambda(t_\alpha)=\pm1\text{ if }
q_{\alpha/2}\ne1\}\). The parameter \(\lambda(t_\alpha)\) is the value of the character at the
rank-one translation, which is `RootData.z`, and \(q_{\alpha/2}\ne1\) is the multipliable case.
The rank-one computation is the reduction to the semisimple rank-one Levi together with the
rank-one factor `RootData.rankOneC` of Casselman, *The unramified principal series of p-adic
groups I*, Compositio Math. 40 (1980), Theorem 3.1, p. 397.
