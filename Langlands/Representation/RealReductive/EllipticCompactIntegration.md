# A compact integral bound for the full discriminant

`exists_elliptic_integral_le` bounds the integral on the elliptic Cartan of
\(|D_G(t)|\varphi(t)\) by a constant times the Haar probability integral
of any nonnegative continuous class function \(\varphi\) on the maximal compact
subgroup. This adapts `CompactCartanOrbitalIntegration` to the discriminant
weight needed in Wallach, *Real Reductive Groups I* (1988), §§7.4.3–5,
pp. 244–247.

In the linear compact group choose the compatible quotient measure. On the
product of the quotient and the Cartan, use the absolute compact denominator
as density. At ambient regular elements this denominator is nonzero by the
discriminant factorization, so the local conjugation pushforward formula
applies. Integrate the sum over the regular branches, weighting each by the
absolute polar determinant at the inverse Cartan element times the test
function on the image. Compactness bounds the extra determinant and
`ellipticFibre_bound` bounds the number of terms by the ambient Weyl group
order. In the product integral class invariance removes the quotient variable.
The two determinants combine into the full absolute discriminant, which
vanishes off the regular locus. Division by the positive finite quotient mass
completes the inequality.
