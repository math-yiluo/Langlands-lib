# Comparing regular rows in exponential coordinates

MW VII.5.9, pp. 831–832, takes a product of local transfer formulas
and then uses equality of stable orbital integrals near the identity on
the simply connected cover. `CoveringChartStatement` is an intermediate
test comparison for that step. It uses the Lie algebra germ coordinates
of `NonstandardGerm` and `NonstandardLocalLift` for the comparison of
VI.5.6, pp. 698–699. The filter and the formulation for sums are derived
here.

Each place has a pair of common parameters for the matching orbits.
A set of rows is small in the sense of `Small` if it contains every
row at every sufficiently small parameter value. The filter `boxes`
has as a basis the products of such sets, with a separate bound at each
place. The map `index` sends tuples of rows to stable regular group
indices. Its image filter is `near`. There is no assertion that these
indices exhaust a particular geometric neighborhood.

For each product extension of local tests \(f_a\), assume that eventually
the stable orbital integral at the group index of \(i\) is
\[
  \prod_{a\in V} k(i,a)\, SO_{i_a}(f_a).
\]
The nonzero factors \(k(i,a)\) may depend on the whole tuple, but are
common to all the tests. Under this assumption there are two conclusions.

* For nonempty \(V\), suppose every raw test of zero stable orbital germ
  admits a finite linear decomposition into product extensions up to a
  remainder of zero exponential germ. The weighted sum of the products
  of the Lie orbital integrals then vanishes on a box. This supplies
  `CoveringGerm.Expands`. In particular the hypothesis does not require
  the individual products to have zero orbital germs.
* If a group class agrees as a germ with a product extension representing
  local stable Lie germs \(z_a\), the same displayed formula holds
  eventually with any representatives of the \(z_a\). The neighborhood
  can depend on the chosen representatives.

Neither the exponential orbital comparison nor the finite decomposition
is proved here. In particular, the statement makes no general assertion
of algebraic tensor generation at archimedean places.
