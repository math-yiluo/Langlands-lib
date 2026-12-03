# Cartan volume comparison for idempotent parabolics

Let \(F\) be a characteristic-zero nonarchimedean local field and \(A\) a
finite-dimensional semisimple algebra with its module topology, in normed
coordinates over \(F\). For an idempotent \(e\), let \(M=C_A(e)\) and let
\(U=eA(1-e)\). Use Borel structures, Haar measures on \(A^\times\) and
\(M^\times\), and additive Haar measures on \(A\), \(M\) and \(U\). Suppose
\(K\subset A^\times\) is a compact open subgroup for which the idempotent
parabolic times \(K\) equals \(A^\times\). Give \(K\) the restricted unit Haar.

Take \(x\in M\) regular in \(A\), with commutative Levi centralizer. Let \(S\)
be the Levi conjugation saturation of the regular points in this centralizer.
`IdempotentParabolicCartanVolumeStatement` bounds, for every measurable
\(f:A\to[0,\infty]\), the integral over the ambient-regular part of \(S\) of
\[
  |\det(\operatorname{ad}Y|_U)|
  \int_{U\times K} f\bigl(k^{-1}(Y+Z)k\bigr)\,dZ\,dk .
\]
The bound is a finite constant times the additive Haar integral of \(f\) on
\(A\). The constant depends on the Cartan and measures and works for all \(f\).

The Levi and ambient Cartans of \(x\) are identified by inclusion, and so are
its unit stabilizers. The compact Iwasawa Haar factorization gives a map of
Levi quotient, upper-corner and compact coordinates to the ambient quotient,
with pushed measure a constant times the ambient quotient measure. This
factorization uses the stabilizer of the Cartan, so it applies to the whole
family of Cartan parameters. On each regular orbit parameter, replace the
upper-corner variable by the commutator with the Levi coordinate. Its additive
Haar change of variables supplies one upper determinant factor and the
weight supplies the second. Together with the Levi Weyl discriminant,
these are the ambient Weyl discriminant by `adjointEtaAbs_idempotent`.
The ambient Weyl formula then bounds the integral on the Cartan saturation
by the integral over the entire algebra.

The comparison implements the additive volume estimate needed for
Harish-Chandra's parabolic descent in *Admissible invariant distributions
on reductive p-adic groups*, AMS, 1999, Lemma 6.4, printed p. 38. It uses
`lintegral_cartanOrbitalPoint` for Weyl integration in both algebras and
`idempotentParabolicHaarFactorization` for the group measures.
