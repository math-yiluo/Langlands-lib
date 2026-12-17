# The spectral curve in a family

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.4.1 (p. 59),
associates a spectral curve to the coefficients of a characteristic
polynomial for $\mathrm{GL}(r)$. Here $r=n+1$. The construction works
for a line bundle $D$ on $X$ over a base $B$ and arbitrary parameters $S$
over $B$. It makes sense before imposing the reducedness condition of the
open in §4.4.1.

`space` is relative affine space. `points` describes maps from a test scheme
over the same base by tuples of global functions. The diagonal weights of
`SpectralPolynomial` give the dilations on the coefficient space and the
incidence space. The latter has coordinates $a_1,\ldots,a_n,t$, where $t$
is the chosen root. Applying `coefficients` to the universal tuple defines
`forgetRoot`. Naturality under ring maps gives the same formula on all
test schemes, and the scaling formula proves equivariance. Twisting by $D$
therefore yields the morphism `incidenceMap` to `coefficientBundle D (n+1)`.

For a section $a$ of the coefficient bundle on $S\times_B X$, `cover X a`
is the pullback of `incidenceMap` along $a$. The same scheme viewed over
$S$ is `curve X a`. Its map `π X a` to the curve family satisfies
`π_projection`, and `isPullback` gives the defining square.

For any chosen twists, `incidenceMap_chart` computes the map in a frame.
Thus `rootsEquiv` identifies lifts of the coefficients with solutions of
$$
t^{n+1}-a_1 t^n+\cdots+(-1)^{n+1}a_{n+1}=0
$$
in global functions. Its inverse inserts $t$ in place of the last coefficient.
The root coordinate restricts by pullback of functions and changes by the
frame ratio, as proved in `root_natural` and `root_change`. The pullback
universal property `liftEquiv` converts maps into the cover to such lifts.
Their composite `coverPoints` proves the equation on all framed tests of
`baseChange`, of which `cover` is the specialization to the twists glued
by `scalarTwist`.
