# Transfer coordinates on tensor tests

For the product calculation in J. Arthur, *A stable trace formula I.
General expansions*, §8, (8.1), and §10, p. 140, consider an enlargement
`Y` from $V$ to $S$. `OrdinaryProducts` specifies the choice of ordinary
basis. In the part of each extended product $\delta\times\ell$, every
ordinary index is a product $\nu\times t$ with $\nu$ over the original
part of $\delta$ and $t$ a bounded class at the extra places. Assume also
linear independence of the extra-place orbital integrals on their test
space. These are hypotheses on the bases and their realizations.

`OrdinaryProducts.transfer` proves the formula

$$
\Delta(\delta\times\ell,\mu\times k)
 = \Delta(\delta,\mu)\Delta(\ell,k).
$$

`orbitalCoordinate` takes a linear left inverse to the map sending a
finitely supported family to its combination of extra-place orbital
integrals, then reads the coefficient at $k$. On a stable orbital integral
it returns the transfer factor by (8.1). `slice` applies this operation in
the second variable of a distribution evaluated on tensor tests. On an
ordinary product it retains the first factor when $t=k$ and gives zero
otherwise. On an extended product it gives the first factor scaled by
$\Delta(\ell,k)$.

`CoefficientCase.coordinate` extends the ordinary coordinate at $\mu$
from one part of the original distribution space to the whole test dual,
using zero on the part if $\mu$ belongs to another part. By checking
on each ordinary basis vector of the enlarged part and using product
injectivity, `OrdinaryProducts.coordinate` identifies the composite with
the coordinate at $\mu\times k$. Applying this to the extended product
proves the formula. This argument does not require a density assertion
about tensors in the enlarged space.

Given any original extended label, `OrdinaryProducts.stable_ne_zero`
also shows that each extra-place stable orbital integral has a nonzero
value on some test. Otherwise its transfer row vanishes by the left
inverse. The product formula and coverage of the ordinary basis would
then make every coordinate of an extended basis vector zero.
