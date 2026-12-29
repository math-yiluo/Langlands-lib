# Flat expansion of a rational block integral in common-Levi coordinates

Use the fixed Weyl lift in AGIKMS v3 §1.7, pp. 24–25, for general linear
blocks over a $p$-adic field. The following change of model and finite
expansion are derived from the compact chart of `RationalFamily`. They apply
to any such presentation from the original blocks to their permutation.

`fromPermuted` sends a vector in the permuted induced model to the induced
model of the pulled back parabolic with the original Levi. At $g$ its value
is the inverse tensor reindexing of the old value at $\dot w g$.
`fromPermuted_flat` uses $\dot w\in K$, so the restriction of this section
to $K$ is fixed when the permuted section comes by compact extension from
parameter zero. This works for an arbitrary parameter curve $r$.

For $r$ entire, let $A$ be a rational presentation with denominator $D$.
Write $J$ for `commonEntry A` and take a flat source family $f$. Then
`commonEntry_expansion` gives finitely many entire functions $c_i$ and
flat target sections $h_i$ with
$$
 J(r(z)) f_z = \sum_i D(r(z))^{-1} c_i(z) h_i(z).
$$
To see this, fix a linear left inverse of compact restriction on the
permuted model at zero. Apply it to the compact numerator on the fixed
source restriction. This gives an entire finite combination of vectors at
zero. The chart identity and invariance of restriction under extension show
that extending back gives precisely the numerator in the required fiber.
Applying `fromPermuted` gives the formula. Both sides use the totalized
inverse at denominator zeros. `commonEntry_meromorphic` clears the
denominator on its nonvanishing locus, giving `LeviParabolic.MeromorphicEntry`
whenever the curve meets that locus. No convergence at a pole is asserted.
