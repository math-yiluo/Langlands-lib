# All twisted Levis above a base Levi

MW IV.1.4, p. 433 uses a direct sum indexed by $\mathcal L(\widetilde M_0)$ with an action of the rational Weyl group of IV.1.1, p. 425. The index runs through the **embedded** twisted Levi spaces containing the given minimal twisted Levi. Two different conjugate subspaces can supply distinct summands.

`LeviInclusion` is inclusion of the twisted subspaces of `MW.LeviSpace` on every test scheme. `MinimalLevi` says that no strictly smaller rational twisted Levi occurs. `LeviEnumeration A L` chooses a presentation for each twisted Levi containing $A$, indexed by $L$. Coverage and uniqueness compare presentations by transport by the identity, so changing the parabolic or the origin without changing the subspace contributes no extra index.

`LeviEnumerationStatement` asserts the following for any base twisted Levi $A$ over a field. Minimality is unnecessary for these conclusions.

* There is such an enumeration on some `Fin n`.
* Every enumeration has a finite index type. Each ordinary Levi subgroup of rational points in the enumeration contains `A.points`.
* For every rational element normalizing $A$ and every index there is exactly one target index to which that element transports the corresponding space.

The finiteness assertion follows from `Langlands.GroupScheme.semistandardSpectralFiniteness`. A maximal split torus of the ambient group inside the ordinary base Levi is common to all the larger Levis. Their ordinary subgroup functors determine their twisted translates because they all contain the same rational origin of $A$. Conjugating a parabolic pair and its origin yields a presentation of the transported space.
