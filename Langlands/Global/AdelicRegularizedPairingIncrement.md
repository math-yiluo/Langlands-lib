# The proper-face increment of the regularized pairing

`RegularizedPairingIncrementStatement` applies to the regularized pairing
defined by a family of regular unitary polynomial expansions on the standard
parabolics. For truncation vectors \(T,S\) in the ambient coroot span and
weakly dominant \(S\), its increment from \(T\) to \(T+S\) is
\[
\sum_{Q\subsetneq G}\ \sum_{I\subseteq Q} \operatorname{vol}(I)\, A_{I,Q}(T,S).
\]
Here \(A_{I,Q}\) is `UnitaryPairingExpansion.relativeFaceIntegral`. It
regularizes along the negative Levi face and integrates the result over
the strict complementary split shell with coroot-coordinate Lebesgue
measure. The coefficient \(\operatorname{vol}(I)\) is the original
weight in `regularizedPairing`.

For a fixed inner index \(I\) and a single exponent, enumerate the
coroot coordinates by `Fin`. Renaming polynomial variables commutes with
translation. It also carries the finite monomial support and the product
of one-variable regularizing factors to the new index set. This identifies
the translated orthant integral in the definition of `regularizedPairing`
with the left side of `relativeConeIntegralRecombination`. Apply that
partition formula term by term and use the equivalence between nested
parabolic pairs indexed first by \(I\) and those indexed first by \(Q\).

At \(S=0\), the strict split shell of a proper outer parabolic \(Q\) is
empty. Relative to the projected cutoff, its root values would be
nonnegative and strictly positive outside \(Q\). Inverse Cartan positivity
forces a strictly positive weight at each of those outside roots, contrary
to the upper weight cutoff. The corresponding regularized contribution
therefore vanishes.
For \(Q=G\), the set of outside roots is empty and the strict base is independent
of \(S\). Its contribution therefore cancels in the subtraction.

The identity is the finite-sum part of the recombination in Delorme
(7.25)–(7.26). The realization of these face values by lower-Levi
automorphic pairings uses the separate comparison of normalized pairings
and quotient Haar measures.

P. Delorme, *On the spectral theorem of Langlands*, Advances in
Mathematics 426 (2023), 109107, §7, journal pp. 29–30.
[Published article](https://doi.org/10.1016/j.aim.2023.109107)
