# Standard parabolic multiplicities for an index-two group

`InitialComponentRouteStatement` is an internal reduction of the Aubert comparisons used in the initial case of AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2 and §7.3, printed pp. 122–129. It concerns the actual induced representation and Jacquet module in a packet table.

Fix a table duality, a table Levi $P$ with Levi group $M$ identified with $\mathrm{GL}_m(E)\times H'$, a continuous group automorphism $\varphi$ of the general linear group with continuous inverse, and a smooth general linear representation $Y$. Write $T(Y,\tau)$ for the pullback to $M$ of the external tensor of $Y$ with the chosen model of $\tau$. Use $*$ for table duality on ambient and residual labels. Let $R$ denote the given standard parabolic. Under `Coordinates`, for every ambient label $\pi$ and residual label $\tau$ one has

$$[i_R T(Y,\tau):\pi]=[i_R T(Y,\tau^*):\pi^*],$$
$$[r_R\pi:T(Y,\tau)]=[r_R\pi^*:T(\varphi^*Y,\tau^*)].$$

Both functors are normalized. These are the two equivalences of Jordan–Hölder multiplicity predicates at each natural number in `InitialRoute.Compared`.

## Coordinates

The nonarchimedean identity subgroup has index two with matched rational realization and terminal data. Center ranks, a finite ordered indexing of the chart roots and a full extension system give the prescribed ambient duality. The ambient Haar measure is regular. The locally compact Levi and standard parabolic admit the indicated decomposition on the identity subgroup, with radical contained therein. An opposite chart pairs $R$ with $Q$ on the same Levi. Both parabolics are closed, have compact left quotient and have continuous Levi projection.

`Labels` identifies each $T(Y,\tau)$ with a Levi model whose dual is isomorphic to $T(Y,\tau^*)$. `Reflects` requires conjugation preserving $M$ and taking the first radical onto the second. The resulting pullback on $M$ acts through $\varphi$ and an inner automorphism of $H'$. `Generic` requires isomorphism of the two normalized inductions on a dense family of unramified twists for the given coefficient.

* If $M$ is contained in the identity subgroup, use its connected chart models for `Labels`. Require reflection from $Q$ to $R$ and genericity for $T(Y,\tau^*)$ for every $\tau$.
* If the distinguished outside involution belongs to $M$, use the locally compact nonarchimedean intersection and a matched Levi chart with its terminal data, finite ordered root indexing and full extension system for the induced center ranks. Require `Labels` for both $Y$ and $\varphi^*Y$, reflection from $R$ to $Q$ and genericity for $T(Y,\tau)$ for every $\tau$.
