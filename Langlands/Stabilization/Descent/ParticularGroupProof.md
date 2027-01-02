# Simple connectedness and finite geometric centre of a particular group

`DescentGeometry.particularGroup` proves
[`ParticularGroupStatement`](ParticularGroup.md). Fix a number field \(F\),
a triplet \(X\) and a [host](ParticularHost.md) \(h\). Write \(G\) for
`X.group.G`. The host supplies a finite extension \(E/F\), a simply
connected semisimple group \(H\) over \(E\) and an isomorphism
\(G\simeq\operatorname{Res}_{E/F}H\). The extension is separable because
\(F\) has characteristic zero. Thus
[`AffineWeil.isSimplyConnected`](../../GroupScheme/SimplyConnected/WeilRestriction.md)
applies to `h.sc`, and `IsSimplyConnected.of_iso` transports the result
along `h.e`. The parameter and twist of \(X\) remain fixed. Both conclusions
concern the underlying group, so the compatibility of `h.e` with the
change of origin and the pinned automorphism needs no further use.

For the centre, `IsSemisimple.finite_center_rationalPoints` first treats
any semisimple group \(M\) over an infinite field \(k\). Its scheme centre
has a finite representative \(z:Z\to M\). The set \(Z(k)\) is finite by
`finite_rationalPoint_of_isFinite`. Its image is the group of scheme-centre
points, which equals the abstract centre of \(M(k)\) by
[`infiniteFieldCenterComparison`](../../GroupScheme/Rational/InfiniteFieldCenterComparisonProof.md).
The comparison uses density of rational points to identify the two
translations by a central point as morphisms.

Take \(k=\overline F\). By `isSimplyConnectedFieldExtension`, \(G_k\)
is simply connected and in particular semisimple. The preceding result
gives finiteness of the centre of \(G_k(k)\). The multiplicative equivalence
`GaloisPointComparison.baseChangeCoeffEquiv` identifies \(G_k(k)\) with
`Geom X.group.G`. Applying `Subgroup.centerCongr` transfers finiteness to
the full centre of this geometric point group.
