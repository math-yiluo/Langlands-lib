# Finite chamber cells

`HeightBlock.ChamberCells` records, for each class $c$ of a measured block
$B$, finitely many disjoint measurable cells $U_i$ of finite measure with
sample points $t_i\in U_i$. The union contains the support of the density.
The density and all differences $H_P-H_{P'}$ between chamber heights are
constant on each $U_i$. This formulation allows the choice of orbit
representative to shift every height by the same vector.

The point block has one cell. For the product of two blocks one takes
rectangles. Their measures are products by the product measure formula
with the second measure s-finite. The densities multiply and the height
differences add. [Restriction of chambers](ChamberRestriction.md) uses
the same cells, since it selects chambers and applies a fixed scaled
linear map to the differences.

For a discrete subgroup $\Gamma$ in the relative space, let
$K_i$ be the [face body](TruncatedFace.md) for $Q$ at $t_i$. Suppose the
projection of one base chamber height belongs to $\Gamma$ at every point.
Then `ChamberCells.truncatedFace` gives the following formula for each
class and every truncation parameter $\xi$.
$$
 B.\mathrm{truncatedFace}(Q,\Gamma,c,\xi)=
 \sum_i \#\{\gamma\in\Gamma\mid \gamma+\xi\in K_i\}
       \,\nu_c(U_i) f_c(t_i).
$$
Indeed, subtracting the base height makes all chamber heights constant
on each cell. [Translation by the projected base height](LatticeTruncation.md)
preserves the truncation weight. Each face body is the convex hull of a
finite set and hence compact. The translated inclusion of the discrete
subgroup is a closed embedding, so the inverse image of that body is
compact and discrete, hence finite. `Truncation.weight_eq_card` rewrites
the indicator sum as its cardinality. The integral vanishes outside the
union and reduces on each cell to the integral of a constant.
