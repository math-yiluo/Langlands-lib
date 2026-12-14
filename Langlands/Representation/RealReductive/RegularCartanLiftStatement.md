# Smooth conjugation coordinates at a regular Cartan element

`Langlands.RealReductive.RegularCartanLiftStatement R` concerns an inner-type real reductive group with its exponential manifold structure. Suppose a regular element $g$ fixes a Cartan subalgebra $h$ pointwise under the adjoint action. There are Lie algebra valued maps $X,Y$ on the group, smooth at $g$ and zero there, such that near $g$,

$$z=\exp X(z)\, (g\exp Y(z))\, (\exp X(z))^{-1}.$$

For every input $z$, $Y(z)$ belongs to $h$ and $g\exp Y(z)$ fixes $h$ pointwise. Only the displayed decomposition is required locally.

This internal form of the exponential conjugation slice uses the splitting of the adjoint fixed space at a regular element of an inner-type group. It supplies smooth local conjugators for the adjoint flag coordinates.
