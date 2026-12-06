# Nonvanishing of Harris characters on left \(K_\infty\)-finite tests

The theorem `harrisCharacterNonvanishing` proves
`HarrisCharacterNonvanishingStatement`. For each Harris real representation
with central character \(\chi^{-1}\) and each Haar measure on the norm-one
section \(G_1\), it constructs a left \(K_\infty\)-finite test function with
positive split-centre covariance by \(\chi\) and nonzero character trace.

The trace-one condition in Clozel–Delorme's pseudo-coefficient theorem is
the source of this nonvanishing problem. The Harris statement requires
nonvanishing for every centrally covariant representation in its domain.
[Clozel–Delorme, *Pseudo-coefficients et cohomologie des groupes de Lie
réductifs réels*, C. R. Acad. Sci. Paris Sér. I Math. 300 (1985), Proposition
1.1(i), p. 385](https://www.i2m.univ-amu.fr/perso/patrick.delorme/reprints-delorme/1985PseudocoeffCRAsSClozel.pdf).

Let \(K\) be the multiplier-one compact factor of \(K_\infty\).
`exists_harrisCompactAverage_projection` gives a left finite weight \(a\)
on \(K\) whose probability Haar average in the representation is a
nonzero finite-rank idempotent \(Q\). Write \(M\) for its range, \(i\) for
the inclusion, and \(q\) for its corestriction. Then \(Q=iq\) and \(qi=1_M\).
For an orthonormal basis \((b_j)\) of \(M\), the function

\[
  L(g)=\sum_j \langle b_j,qP(g)i b_j\rangle
\]

is continuous on \(G_1\) and has \(L(1)=\dim M>0\). The proof chooses a single
nonnegative smooth bump \(\varphi\) with \(\varphi(1)=1\) and compact support
in the open set where \(\operatorname{Re} L>0\). The convolution \(a*\varphi\)
is smooth and compactly supported on \(G_1\). The scalar character is
continuous because it is a normalized matrix coefficient of the scalar
action evaluated at the inverse scalar. `TestFunction.ofNormOne` therefore
extends both section functions with the prescribed covariance.

Each left \(K_\infty\)-translate of the extended convolution factors through
a scalar and a left translate of \(a\). This follows from the split-centre
factorization and the convolution translation identity. The extended
convolution thus has a finite-dimensional left orbit span.

Fubini and left invariance identify its integrated operator with
\(i(qP(\varphi))\). The finite-dimensional compression formula proves
trace class and computes its trace on \(M\). Commuting the finite diagonal
sum and the coefficient maps with integration gives
\(\int_{G_1}\varphi(g)L(g)\,d\mu(g)\). Its real part is positive since the
real integrand is continuous, nonnegative, and positive at the identity,
and Haar measure is positive on nonempty open sets.
