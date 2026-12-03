# Determinant-weighted parabolic volume

Let \(A\) be a finite-dimensional semisimple algebra in normed module
coordinates over a characteristic-zero nonarchimedean local field, with
Borel measurable structures. Let \(e\) be an idempotent and let its Levi
algebra \(M=C_A(e)\) contain an ambient-regular element. For a compact
open subgroup \(K\) that gives the parabolic Iwasawa factorization, use
Haar on the ambient and Levi unit groups, and additive Haar on the two
algebras and on \(U=eA(1-e)\). Give \(K\) the restricted unit Haar.

`IdempotentParabolicVolumeStatement` gives a finite constant \(c\) such
that for all measurable \(f:A\to[0,\infty]\),
\[
  \int_{M\times U\times K} |\det(\operatorname{ad}Y|_U)|
       f(k^{-1}(Y+Z)k)\,dY\,dZ\,dk \le c\int_A f\,dX.
\]

The ambient discriminant restricted to \(M\) is a polynomial in Levi
coordinates. Its value at the given ambient-regular point is nonzero,
so the polynomial zero-set lemma gives a conull ambient-regular part of
\(M\). Each regular Levi Cartan class meeting this part has a representative
that is also regular in \(A\). Select one such representative per class
and apply `idempotentParabolicCartanVolume` on the corresponding Levi
saturations. The ambient-regular part is covered by these finitely many
saturations. Subadditivity of the nonnegative integral and a finite sum
of the Cartan constants give the asserted bound.

This volume comparison is derived for the weighted parabolic descent in
Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups*, AMS, 1999, Lemma 6.4, printed p. 38. It uses
`finiteRegularCartanClasses` to sum the two-Weyl-formula comparison in
each Cartan and `Langlands.Analysis.ae_eval_ne_zero` to discard the
singular Levi coordinates.
