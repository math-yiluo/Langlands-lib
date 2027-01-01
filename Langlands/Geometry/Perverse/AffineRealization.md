# Artin vanishing on affine étale tests

`testVanishing` proves the vanishing input of `oneSided_of_tests` for a
perverse object $A$ over a finite field. It gives the two vanishings of
$H_c^{-1}$ needed for the left exactness argument in Beilinson, Bernstein
and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), Proposition 5.3.1,
pp. 134–135. The proof uses `affineUpper` and middle duality.

For an étale test $j:U\to X$, the pullback $j^* A$ belongs to the
middle heart. The upper inequality is `le_pull_etale`. For the lower
inequality, smooth purity in dimension zero gives $j^*\simeq j^!$ on
bounded constructible objects, first on the unit and then by the purity
tensor map. Hence $D j^* A\simeq j^* D A$ and the upper inequality
applies again.

For affine $U$ the map $a:U\to\operatorname{Spec} k$ is affine. On
$B=j^* A$, `affineUpper` gives the upper middle bound zero for $Ra_*B$.
Applying it to $DB$ and using Verdier exchange gives the lower middle
bound zero for $Ra_!B$. On the point these imply the corresponding ordinary
bounds by `ordinary_of_le` and `ordinary_of_ge`. Weil realization commutes
with both images and transfers vanishing of the ordinary cohomology
sheaves in all positive and all negative degrees, respectively.

Middle duality puts $D A$ in the same heart as $A$. Apply the compact
support vanishing in degree $-1$ to both $j^* A$ and $j^* D A$.
Writing $R$ for Weil realization, the pullback comparison identifies the
first realization with $j^*R(A)$. For the second, use the same comparison
and then `dualRealization` to obtain
$$R(j^* D A) \simeq j^*R(D A) \simeq j^*D(R(A)).$$
Applying $H^{-1}Ra_!$ to these isomorphisms gives the two assertions of
`testVanishing`.

`weightSubquotients_of_detection_and_square` supplies `testVanishing` to
`weightSubquotients_of_tests_and_square`. Its remaining hypotheses are
`TestDetection` and `SquareBounds` over all finite fields.
