# Principal twisted Aubert transfer in a local packet system

`LocalSystem.PrincipalCompatibilityStatement` gives a geometric criterion
for the principal case of B. Xu, *On Mœglin's parametrization of Arthur
packets for p-adic quasisplit Sp(N) and SO(N)*, Canad. J. Math. 69 (2017),
Appendix A, pp. 946–950, (A.1). The application is the ECR1 argument of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, p. 102.

## Objects and hypotheses

Fix a local system $L$, an Aubert family $U$ of its packet table and a
co-tempered key $x$ within its degree bound. Let $D$ be the transfers
of this same system. The [GL comparison](LocalAubertGL.md) $Y$ relates
the original key of the swap to $x$, and $A$ supplies the
[principal parabolic and orbital data](LocalPrincipalData.md) for $Y$.
Use the measures of these groups and the restriction of the classical
measure to the identity subgroup.

* The connected classical group is second countable, the ambient GL
  twist is involutive and each standard ordinary radical is unimodular.
* `PresentsRows` identifies the principal matching of $D$ with the
  ambient orbital equations of $A$.
* [`CosetDescent`](LocalPrincipalCosets.md) gives the comparisons of
  normalized orbital values on sufficiently deep translated cosets,
  with the central powers of the transfer coefficients.
* [`FactorDescent`](LocalPrincipalGeometricInduction.md) gives measured
  orbit extensions, restrictions of the root and pairing data and a
  common absolute normalization for the induction calculation.
* `Normalized` identifies the neutral-component value of $U.J$ on
  connected tests with the ordinary sum of induced Jacquet characters
  weighted by $(-1)^{\dim A_{P'}}$.

These are explicit hypotheses on a realization. The criterion does
not construct the common packet system or verify its geometric data.

## Conclusion

Suppose a finite virtual character $v$ on the classical group agrees
with `Y.transport.inputTrace` on every matching pair. Then on every
matching pair the character obtained by applying $U.J$ to $v$ agrees
with `Y.cuts`. This latter distribution sums the unsigned twisted
induction terms over reflection-stable cuts with sign
$(-1)^{\dim(A_P)_\theta}$. Both GL distributions are in the test
coordinates and Haar measure at $x$.

This is precisely `D.PrincipalAubert x U.J Y.transport.inputTrace Y.cuts`.
It supplies the transfer argument of
[`AubertFamily.principal_of_aubert`](LocalAubertTransfer.md). Change of
key, ECR1 and the packet presentation at the original key are separate
arguments to that theorem.
