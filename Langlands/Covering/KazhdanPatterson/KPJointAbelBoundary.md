# Two formulas for the local split weight

At a place $v$, let $Z$ denote `abelPlaceHeight` and $\ell$ the normalized
logarithm `abelPlaceLog`. Write $n(t)$ and $\bar n(t)$ for upper and lower
unitriangular matrices, and $w$ for the matrix interchanging the two basis
vectors. The relative difference $d=(t_0-t_1)/t_0$ for an ordered regular
rational pair is the inverse of `splitShearScale` projected to this place.
This is `abelPlaceDifference`.

For $d$ invertible, `abelRegularWeight` is

$$ Z(g)+Z(w n(x/d)g)-\ell(d). $$

`placeAbelWeight_eq_regular` identifies it with the local contribution of
`KPJointSplitPlaceAbel` for the projected additive parameter $x$ and the
matrix $g$ of the translated compact parameter. Indeed, the first upper
shear leaves the height unchanged. The diagonal correction in the second
flag contributes $-\ell(d)$ by `abelPlaceHeight_diagonal`.

For $x$ invertible, `abelBoundaryWeight` is

$$ Z(g)+Z(\bar n(d/x)g)-\ell(x). $$

These formulas agree where both apply. The matrix identity
`abelFlag_factor` gives the change of coordinates

$$
 \operatorname{diag}(d^{-1},d) w n(x/d)
 = \operatorname{diag}(-x^{-1},x)n(-x/d)\bar n(d/x).
$$

The proof checks entries over a commutative ring with $x,d$ units. Applying
the two transformation laws of `KPJointPlaceFlags`, and using
$\ell(-x^{-1})=-\ell(x)$, gives `abelRegularWeight_eq_boundary`.

The second expression makes sense for $d=0$. Whenever $d$ tends to zero,
$x$ tends to a unit $y$ in the unit group and $g$ tends to $a$,
`tendsto_abelRegularWeight` gives the limit $2 Z(a)-\ell(y)$ by continuity
of the lower shear, the height and the logarithm. This is a pointwise
limit with a nonzero limiting additive coordinate.
