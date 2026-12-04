# The equal-block cell identity in the cover

Let \(F\) be a nonarchimedean local field, \(r>0\), and \(n\) nonzero
in \(F\). The cover is a central cocycle extension of \(\mathrm{GL}_{2r}(F)\)
by \(\mu_n(F)\). The identities are equalities in the cover group.

`kpUpperBlockLift` and `kpLowerBlockLift` send the additive matrix coordinates
of the two opposite radicals to their canonical splittings in the cover.
`kpSignedBlockWeyl` is the product of the lifted upper element at `−I`, the
lower element at `I`, and the upper element at `−I`. This is the signed word
at the start of Kaplan–Lapid–Zou (2023), §6.3, p. 1076.

The diagonal conjugation formulas lift from the block matrix calculation. For
each matrix coordinate, divide it by the cover degree and use the `n`-th
powers of the two proposed lifts of that divided coordinate. They agree
because their projections agree and the central kernel is killed by `n`.

Write `w` for the signed Weyl lift and `j₁` for any lift of `diag(x,I)` for
invertible `x`. The identity `kpSignedBlockWeyl_mul_upper` writes `w U(x)` as
`U(−x⁻¹) j₂ j₁⁻¹ L(x⁻¹)`, where `j₂ = w j₁ w⁻¹`. The defining word gives
`w U(I) = U(−I) L(I)`. Conjugation by `j₁` takes `U(I)` to `U(x)`.
Moving `j₂` past the upper factor and `j₁⁻¹` past the lower factor gives
exactly the displayed product. This is the lifted factorization of
Kaplan–Lapid–Zou (2023), §6.3, Lemma 6.8(2), equation (6.9), p. 1077.
