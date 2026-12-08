# Continuation and imaginary-axis holomorphy of the cuspidal-pair Eisenstein coefficient

`Langlands.Global.cuspidalPairEisensteinHolomorphyUniverseZero` proves
`CuspidalPairEisensteinHolomorphyUniverseZeroStatement` by applying
`CuspidalPairEisenstein.cuspidalPairEisensteinHolomorphyReduction.{0}` to
`CuspidalPairEisenstein.cuspidalPairEisensteinJointContinuationUniverseZero`.
The latter gives joint continuation of the two-block Eisenstein series over
number fields in `Type`. The reduction defines \(E_c(s)\) by taking the
generic coefficient of the continued series \(E(s,\cdot)\) at the identity.
[Statement](CuspidalPairEisensteinHolomorphyUniverseZeroStatement.md) ·
[Joint continuation proof](CuspidalPairEisensteinJointContinuationUniverseZeroProof.md)

At any \(s_0\) the joint continuation gives a local family \(h(s,g)\)
equal to \((s-s_0)^m E(s,g)\) off \(s_0\).
`CuspidalPairEisenstein.differentiableOn_genericCoeff` descends the
integrand to the compact upper unipotent quotient and differentiates the
integral there. Writing \(H(s)\) for the resulting holomorphic coefficient
of \(h(s,\cdot)\), homogeneity gives
\((s-s_0)^m E_c(s)=H(s)\) off \(s_0\). The extra factor \(s-s_0\) gives
\((s-s_0)^{m+1} E_c(s)=(s-s_0)H(s)\) also at \(s_0\), proving
meromorphy. For \(s_0=iy\) the joint continuation gives \(m=0\) and
\(E(s_0,\cdot)=h(s_0,\cdot)\), so \(E_c=H\) throughout the
neighborhood. On the right half-plane of agreement with the actual
Eisenstein sum, substituting that sum under the integral gives
`CuspidalPairEisenstein.coeff`.
[Compact integration reduction](CuspidalPairEisensteinHolomorphyReduction.md)

The compact integration step is the passage from the Eisenstein series
to its generic coefficient in Shahidi, *On Certain L-Functions* (1981),
proof of Theorem 5.1, pp. 351–352, especially p. 352. The series-level
inputs correspond to Mœglin–Waldspurger, *Spectral Decomposition and
Eisenstein Series* (1995), II.1.5, pp. 85–86, and IV.1.8(a),
IV.1.9(c)–(d), and IV.1.11(a)–(b), pp. 140–141. The general continuation
and root-hyperplane form are in Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series* (2024), Theorem 2.3(1), (6), p. 191, and
the corollary of §8.6, p. 226. For imaginary-axis holomorphy with
square-integrable inducing data see Lapid, *On Arthur's asymptotic inner
product formula of truncated Eisenstein series* (2011), Proposition 6,
p. 329.
