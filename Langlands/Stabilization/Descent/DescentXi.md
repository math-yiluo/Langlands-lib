# The order of the fixed component group in stable descent

`DescentXiStatement` compares the powers of the component order in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.3.2, pp. 788–789, and VII.5.8, pp. 828–830.

Let \(Z=Z_G(\epsilon)\) and \(\Xi_\epsilon=Z/G_\epsilon\).
`Projection` supplies an equivariant surjection on geometric points with
kernel the image of the identity component. Given the normalizer diagram
for the normalized pair \(q\), the first conclusion identifies the actual
`Input.FixedXi` of the centralizer with the chamber stabilizer. This
is the count in VII.5.8(4) on p. 829. The premises include the component
and chamber calculations of `DescentComponents` and `DescentFixed`.

Write \(m=|\Xi_\epsilon^{\Gamma_F}|\) and let \(b\) be `base`, the
unipotent evaluation after stable descent multiplied by
\(\tau(G)/\tau(G_\epsilon)\). On the elliptic locus with the prescribed
outside levels, the definition printed on p. 789 and implemented by
`CentralizerModel.factor` gives \(m b\). In the application of that
definition to the auxiliary group on p. 828 the displayed component
order occurs with exponent \(-1\). The reciprocal order also occurs
after the component comparisons on p. 830.

Holding the other factors, measures and test map fixed, changing the
exponent alone gives \(m^{-1} b\). The statement proves that the first
distribution is \(m^2\) times the second. They agree exactly when
\(m=1\) or \(b=0\), with the analogous criterion on each test. This
calculation concerns the component factor alone. Comparing auxiliary
groups, modified Tamagawa numbers and test maps requires additional
identities. The calculation makes no choice of a correction to the
printed formulas.
