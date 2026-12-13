# Stable sums as matching linear forms

The regular stable orbital sums used in the product comparison of Clozel
(1990), §6.1, pp. 282–285 are linear in the test functions. This module
makes the relevant choices of measures and representatives explicit.

`ChartOrbitalFamily` comprises a system of representatives and compatible
orbital measures with integrability on all test functions. Its `stableLinear`
map sums the orbital integrals. Integrability permits addition under each
integral. The map agrees with the signed orbital sum for constant sign one.

`StableFamilies` relates the ordinary and twisted families by transport
from the same centralizer Haar measure. Existence follows from finiteness of
regular classes, existence of transported measures, and integrability of
regular orbital integrals. Regularity of a point in either fibre, or of its
norm on the twisted side, follows by ambient conjugation. Applying regular
stable matching to these choices identifies the two linear forms on the
given pair.

`stable_prod_of_core` applies `matching_prod_of_core` to the restrictions of
these forms to the spherical subspaces. It gives an identity between sums
of products of local stable sums when the corresponding sums of products
of Satake transforms agree at every tuple of unramified characters.
