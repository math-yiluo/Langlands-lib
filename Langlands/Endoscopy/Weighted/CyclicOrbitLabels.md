# The full integral test and compact labels on a cycle

Fix a local indexed orbit list with a Frobenius-invariant test on $G/K$ pulling back to the prescribed test on $G/K^f$. For a Frobenius cycle of length $n+1$, `fullCoordinate` projects $G^{n+1}/K^{n+1}$ to each $G/K$. The test `cycleTest` requires that every projection pass the original test. Its pullback to the quotient by the fixed integral subgroup agrees with the test of `LocalOrbits.cycle` coordinate by coordinate. Frobenius invariance follows by reindexing the successive coordinates and using the given invariance for the last coordinate returning to the first. `familyTest` transports these tests through the subsequent normalization of representatives, which leaves the test itself unchanged.

For a representative with stabilizer preimage $H$ in the centralizer $J$ and a subgroup $C\subset J$, the cyclic representative has stabilizer preimage $\Delta H$ by `cycle_level` of `CyclicOrbitList`. The diagonal is injective by evaluation at zero. Thus its restriction to $C$ is an isomorphism onto $\Delta C$, and two elements differ by an element of $H$ exactly when their images differ by an element of $\Delta H$. The equivalence `cycleLabels` is the induced map

$$
 C/(H\cap C) \simeq \Delta C/(\Delta H\cap\Delta C).
$$

It preserves the relative index by equality of cardinalities. In particular both the full geometric test and the compact label count can be used over the geometric factors of a closed point.
