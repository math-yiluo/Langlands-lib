# Computing the determinant in corner coordinates

`det_of_finrank_corner` proves `DetOfFinrankCornerStatement`. The argument
uses the matrix unit relations from the split algebra of
`HarrisKottwitzMatrixUnitGenerator` and the determinant of a product of linear
maps, as in `HarrisKottwitzHodgeColumns.det_hodgeAction`.

## Coordinates for the action

Write $E^s_{jl}$ for `splitUnit k s j l`. Put
$C_s=\operatorname{im}a(E^s_{i(s)i(s)})$. The dimension hypothesis gives
coordinates $b_s\colon C_s\simeq k^{w(s)}$ by `finBasisOfFinrankEq`.
For $v\in X$, the vector $p_{sj}(v)=a(E^s_{i(s)j})v$ belongs to $C_s$
because the chosen diagonal matrix unit fixes it. In
`exists_corner_coordinates` the column indexed by $(s,r)$ has entries
\[
 e(v)_{(s,r),j}=b_s(p_{sj}(v))_r,\qquad r\in\mathrm{Fin}(w(s)).
\]
To recover a vector from columns $y$, apply $b_s^{-1}$ to the row
$(y_{(s,r),j})_r$, obtaining $u_{sj}\in C_s$. Form the sum
$\sum_{s,j}a(E^s_{j i(s)})u_{sj}$. By `splitUnit_apply_apply`, applying
$p_{sj}$ to this sum singles out $u_{sj}$, since the corner projection is
the identity on its image. In the other direction, starting with $v$ gives
$\sum_{s,j} a(E^s_{jj})v=v$ by `sum_splitUnit_apply`. These two calculations
establish the linear equivalence.

The row identity `splitUnit_mul_row` gives
$E^s_{i(s)j}x=\sum_l (x_s)_{jl}E^s_{i(s)l}$. Thus in these coordinates
$a(x)$ acts on each column $(s,r)$ by `Matrix.toLin' (x s)`.
`LinearMap.det_conj` and `LinearMap.det_pi` compute its determinant as the
product of the column determinants. `Fintype.prod_sigma` groups them by
$s$, yielding $\prod_s \det(x_s)^{w(s)}$. Only the coordinate change is
inverted. Singular $x_s$ are allowed, and $w(s)=0$ gives an empty product.

## Application to the prime-local order

Use the geometric chart, residue map, completed order chart and unramified
hypothesis of `HarrisKottwitzOrderSplit`. For a ring action `b` of `Dat.order`
on a finite-dimensional space over the residue extension,
`det_splitAction_of_corner` applies the result to `splitAction B r H hu b`.
The factors are indexed by the complex embeddings of $K$.

For a finite family $a_t$ of order elements and coefficients $z_t$,
`det_orderReduction_of_corner` takes $x=\sum_t z_t\,\mathrm{orderReduction}(a_t)$.
Linearity and `splitAction_reduction` give
\[
 \det\left(\sum_t z_t b(a_t)\right)=
 \prod_s\det\left(\sum_t z_t\,\mathrm{orderReduction}(a_t)_s\right)^{w(s)}.
\]
In particular the order basis and `C.hodgeFunction` give the product in
`eval_determinant_reduction` of `HarrisKottwitzOrderDeterminant`. The two
specializations assume only the corner dimensions in addition to the data
for the split action and finite dimensionality. They require no determinant
condition or infinitude hypothesis.
