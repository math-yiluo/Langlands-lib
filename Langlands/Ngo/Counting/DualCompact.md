# Compact cohomology from dualizing complexes

Let \(K\) be a field of positive characteristic, \(\ell\) an invertible
prime and \(D\) a `Langlands.Geometry.Dualizing.Family` over \(K\).
For a finite type scheme \(a_X:X\to\operatorname{Spec} K\) put
\(C_X=R(a_X)_*\omega_X\) as in
`Langlands.Geometry.Dualizing.Sections`. The object `dualCompactGroup` in
degree \(i\in\mathbf Z\) is
\[
  \operatorname{Hom}(\mathbf 1[i],C_X)^\vee .
\]
The Hom is taken in the derived category on the geometric base point when
\(K\) is algebraically closed. In general the base point is
\(\operatorname{Spec} K\). The scalar action is that of `gradedHom`, and
the dual is the algebraic linear dual over \(\overline{\mathbf Q}_\ell\).
For finite \(f:Y\to X\), `dualCompactMap` is the transpose of the map on
these Hom spaces induced by `Family.traceMap` from \(C_Y\) to \(C_X\).
These definitions apply without a separation assumption.

## Separated comparison

`DualCompactStatement` assumes \(K\) algebraically closed and the separated
normalization `D.Normalized`. It asks for simultaneous linear isomorphisms
on separated finite type schemes
\[
 e_X^i:\operatorname{Hom}(\mathbf 1[i],C_X)^\vee
 \simeq \operatorname{Hom}(\mathbf 1[-i],R(a_X)_!\mathbf 1_X).
\]
The right side is `compactGroup` in
`Langlands.Ngo.Counting.GeometricCompact`. For every finite \(f:Y\to X\)
between these schemes the isomorphisms must carry `dualCompactMap` to
`compactMap`, the pullback induced by `compactUnitMap`. This includes
automorphisms and finite endomorphisms as well as finite étale covers.

The formulation comes from the two adjunctions for \(a_X\) and the
normalization \(\omega_X\simeq a_X^!\mathbf 1\). They suggest pairing the
un-dualized graded group with compact supports by evaluation into the unit
shifted by \(-i\). Compatibility with finite trace is essential for
identifying the action of the base change of a model Frobenius with the
action in the compactly supported trace formula. This is an internal
duality statement for the application to Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §8.1.6 and §8.1.13–14.
