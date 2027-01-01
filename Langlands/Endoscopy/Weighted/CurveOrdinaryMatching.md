# The matching sum on closed places

Fix `CurveFrame.OrbitCoordinates` for a smooth affine commutative group with
geometrically connected fibres on a smooth separated curve over a finite
field. The geometric curve is integral and Noetherian. Use an unframed
Picard representation and assume the geometric generic fibre of the group
is a torus. The calculation applies in particular to the coordinates of
`CurveOrdinaryPlaces`, whose local values are the ordinary chart indices.

Write $R$ for the cyclic family, $\phi$ for its Frobenius, $P$ for the
principal subgroup and $\partial t=t/\phi(t)$. For a restricted tuple $c$
of cells and a central adele $j$, `matching_sum` proves

$$
  \operatorname{parameter}(c)/(\phi j)^{-1}\in P\,\operatorname{im}\partial
  \quad\Longleftrightarrow\quad
  \sum_x \operatorname{contribution}_x(\operatorname{value}_x(c_x))
    = \operatorname{obstruction}(j).
$$

The right hand side is in the additive form of the coinvariants of the
Picard component group. `indexSum` takes this sum over the original closed
places. A place occurs once, regardless of its degree.

## Proof

`IndexedOrbits.finite_support` starts with the adelic parameter. Its local
components vanish cofinitely by the restricted product and the integral
Lang condition in the local action. Reading the component through the
local index isomorphism gives the negative of the value of the chosen
cell, so those values vanish cofinitely too. The cyclic orbit list retains
the original values. Applying this argument to the curve action gives
`finite_index_support`. Each contribution is additive, so the sum reduces
to the finite set of nonzero indices. `OrbitCoordinates.matching` on that
set gives the equivalence.

`indexEquiv` uses the same tuples on both sides, changing only their
membership proof. The action transported from the curve equals the
cyclic Frobenius by `action_eq`, and the principal and boundary tests are
independent of the chosen degree kernel satisfying the centralizer
conditions. For the fixed points, `FrobeniusCentralizer.fixed_comap` shows
that if a homomorphism has image the full Frobenius fixed subgroup, the
image of the inverse image of the degree kernel is exactly the degree-zero
fixed subgroup. This is the subgroup image and inverse-image formula.
