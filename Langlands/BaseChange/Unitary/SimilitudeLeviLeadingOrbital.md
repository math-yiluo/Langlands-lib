# The leading orbital functionals in Levi coordinates

Fix a field chart of the base coefficient algebra, a tuple of leading blocks $x_j$ regular semisimple in that chart and orbital measures for their field images. `LeadingReference` is the product of those field centralizers and `leadingReferenceMeasure` is the product of the chosen centralizer measures. It is two-sided Haar by closedness of the centralizers and the finite product Haar formula. `leadingFunctional` gives the corresponding field orbital functionals on the spherical algebras, with the size of block $j$ written as $r_j+1$.

The two maps out of this reference group encode the normalizations needed for orbital evaluation.

* `leadingBaseMap` inverts the field chart and conjugates by $a_j^{-1}$ in each block. `evaluates_baseLeading` evaluates products of double cosets at $a_j^{-1}x_j a_j$ by the product of the field functionals on `baseLeadingTest`.
* `leadingUpperMap` extends coefficients and conjugates by $z_j$. When $z_j^{-1}N(y_j)z_j$ equals the extension of $x_j$, `evaluates_upperLeading` evaluates products of double cosets at the upper tuple $y$ by the same functionals on `transferredLeadingTest`.

Both maps are continuous. In each case the embedded centralizer measure is the pushforward of the reference measure and the orbit functions are integrable. The proofs apply `evaluates_level_pi` to `exists_baseLeadingOrbit` and `exists_upperLeadingOrbit`, using transport from field Haar and the étale integral Haar theorem for right invariance. The identification of the upper norm uses `baseChange_linearBlockBaseEquiv` and the equality of cyclic and ordered norms.

If the leading norm fibre is empty, `leadingNormFibre_nonempty_iff` exhibits a nonnorm block. Its transferred functional vanishes by `sphericalOrbital_transferred_eq_zero`, giving `leadingFunctional_prod_eq_zero`.
