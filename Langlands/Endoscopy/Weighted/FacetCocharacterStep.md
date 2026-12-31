# Translating split bounds by a rational cocharacter

The cocharacter comparison in `FacetIndexBounds` needs the action on all
point fixers. `Chart.InApartment.exists_translation` evaluates the
cocharacter at the uniformizer of the field frame. Its image belongs to
the dynamic centralizer and hence to the parabolic. Naturality of the
affine points of the multiplicative group passes this evaluation to the
separable closure. By `Chart.adjoint_point_expand`, a root coordinate of
weight \(n\) is multiplied by the \(n\)-th power of the uniformizer.
The valuation increases by \(n\). This is the change in the required
depth when the toral point moves by \(-n\) on that root. The toral part
is unchanged.

`Chart.map_fixer_of_translation` applies the transported bounds to the
conjugate action, using surjectivity of the geometric adjoint. The
valuation heights of the conjugator and its inverse cancel. This gives
conjugacy of the full fixers without imposing any condition on the
central coordinates of the translation.
