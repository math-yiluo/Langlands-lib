# Changes of Iwasawa compact with square-integrable inducing cutoffs

Let \(P_I\) be in a standard family over a number field in universe
zero. Use two maximal Iwasawa compacts \(K,L\) for \(P_I\). The
archimedean point \(b\) conjugates the archimedean part of \(K\) to
that of \(L\). The matrix representation and differential data are
fixed throughout.

`SquareIntegrableCompactTwistComparisonStatement` gives a finite
family of \(A^2_{P_I}\) functions for \(L\) from one such function
for \(K\). For every spectral parameter and every argument, the
\(K\)-twist evaluated at the right translate of the argument by \(b\)
is a finite sum of their \(L\)-twists with the exponentials of fixed
linear forms. `squareIntegrableCompactTwistComparison` proves the
assertion.

The functions are the height-difference cutoffs from
`WavePacketCompactChange`. These functions are automorphic for \(L\)
and give the parameter-twist identity. To see that they are square
integrable, first right translate the original inducing form to the
conjugate compact, then pass to \(L\), which has the same infinite
projection. The height difference is constant under left
multiplication by \(P_I(\mathbb A)\), so cutting preserves the
split-component covariance. At an Iwasawa point \((k,[m])\), the
height fibre depends only on \(k\). Each weighted squared norm is
the corresponding measurable indicator times that of the translated
form. This gives integrability of each cutoff.

The result compares the Iwasawa twists in the defining series of
Bernstein–Lapid, *On the meromorphic continuation of Eisenstein
series*, §2.2, (2.1), printed p. 191, with the square-integrable
inducing space of Lapid, *On Arthur's asymptotic inner product
formula of truncated Eisenstein series*, §2, printed p. 311.
