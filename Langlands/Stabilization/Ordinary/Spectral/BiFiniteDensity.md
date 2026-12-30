# Ordinary density for two-sided compact-finite outer tests

This is an auxiliary step in the level character calculation for Arthur,
*A stable trace formula I*, §3, pp. 38–39 and §6, pp. 88–89. It verifies
the finite product expansion for a class of outer indices in the ordinary
trace calculation.

`Factors.BiFinite i` requires that each local kernel at index \(i_v\) have
finite-dimensional span of left translates by the specified compact
subgroup. The `Factors` data already provide this property for its
involution. For a realization at a level containing every infinite place
of a connected reductive group, and an ordinary unitary class \(\pi\),
`Realization.density_expansion` gives a uniform finite expansion
\[
 D_i\bigl(s(x)y\bigr)=\sum_t w_t(x)\prod_v c_{t,v}(x)(y_v)
\]
on every family of translates of the product of the individual height
kernels. The functions of \(y_v\) are continuous. The assertion is
pointwise and makes no separate regularity claim on \(w_t\).

`finite_integrated` uses the intertwining identity on the orbit span of
a test function. The compact translates of its integrated action on a
fixed vector belong to the image of that finite span. For the outer
operator \(T\), its adjoint integrates against the original product of
local kernels. `finite_product` and the extra left finiteness show that
each \(T^*e_j\) is compact finite. Compressing to the range of \(T\) and
taking the trace in an orthonormal basis \((e_j)\) gives the diagonal
coefficients of precisely these vectors. The compact subgroup is compact
by `subgroup_compact`, and admissibility comes from the realization.
`LocalHeightProduct.separated` and `SeparatedActions.expansion` now give
the formula. The argument leaves detection by these outer indices and
matching with the endoscopic terms separate.
