# Moving determinant of the semisimple part

`movingDet_jordan` is a linear algebra comparison for the discriminant
in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), II.1.2, pp. 185–186, and V.1.3, p. 474. It explains why
one can pass to the semisimple part of the differential in the real
regular comparison of `RealUnitWeight`.

Let \(a=s+n\) be the additive Jordan decomposition on a finite-dimensional
real vector space. Set \(b=1-a\) and \(c=1-s\). The hypotheses give
\(\ker b^2=\ker b\) and nonvanishing of the determinant induced by \(b\)
modulo its kernel. Both are available at a semisimple twisted element
from `TwistedSemisimple.ker_displacement` and
`TwistedSemisimple.movingDet_ne_zero`.

If \(ax=x\), then \(t\mapsto tx\) intertwines the identity on
\(\mathbb R\) and \(a\). Functoriality of the semisimple part implies
\(sx=x\). Conversely, if \(cx=0\), then \(bx=(b-c)x\). The two operators
commute, so \(b^kx=(b-c)^kx\), which vanishes for sufficiently large
\(k\) by nilpotence. Repeatedly applying the kernel hypothesis gives
\(bx=0\).

Pass to the quotient by the common kernel and write \(B,C\) for the
induced operators. The surjective quotient map intertwines \(b-c\)
with \(B-C\), preserving nilpotence. Now \(B\) is invertible and
commutes with \(C\), so \(B^{-1}(B-C)\) is nilpotent. The factorization
\[
 C=B\bigl(1-B^{-1}(B-C)\bigr)
\]
and `det_one_sub_of_isNilpotent` give equality of the two determinants.
