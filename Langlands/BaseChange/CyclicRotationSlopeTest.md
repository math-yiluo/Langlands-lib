# The slope of a repeated parahoric rotation test

Let \(F\) be a nonarchimedean local field, \(\varpi\) an order-one
uniformizer, and \(N=bs>0\). For a block shape \(\alpha\) of size \(s\)
and \(a\in\mathbb Z\), consider the normalized indicator of
\(\xi^{as}I_{\alpha^b}\), where \(\xi\) is the Iwahori rotation and
\(\alpha^b\) repeats the shape \(b\) times.
`cyclicRotationSlopeTest` shows that this test is bi-Iwahori-invariant
and is fixed by `compactSlopeCutoff` with exponent \(b\) and any scalar
\(c\) of order \(-a\).

The column parahoric invariance with column size one gives the
Iwahori invariance. The element \(y=\xi^{as}\) normalizes
\(I_{\alpha^b}\). For each \(g\) in the coset, induction gives
\((y^j)^{-1}g^j\in I_{\alpha^b}\). Since \(\xi^N\) is the scalar
\(\varpi\), \(y^b\) is the scalar \(\varpi^a\). Hence \(cg^b\) is a
parahoric element times a scalar of valuation one. The proof lifts
its integral entries to the valuation ring to obtain integral
characteristic polynomial coefficients, and its unit determinant
makes the constant coefficient a unit. This verifies the criterion
for the cutoff on the entire coset.

The support argument uses the periodic parahoric and compact
rotation coset of Waldspurger's §IV.1.
[Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires*](https://doi.org/10.4153/CJM-1991-049-5)
