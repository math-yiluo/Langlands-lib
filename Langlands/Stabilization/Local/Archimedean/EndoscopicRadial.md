# The endoscopic differential matrix

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.2.3, pp. 1007–1012, and the inversion argument of IX.2.4, pp. 1012–1013, give the following calculation for a real K-space. `EndoscopicRadial` uses the notation of `DifferentialSystem` for the centres, Levi intervals, tests and differential equations. `I` labels the matching tori. `R` is the algebra for a single component and `matrix` realizes arrays over it as operators on the whole family. The maps on the common symmetric algebra are used on the centres, with the restrictions to intermediate centres represented by the same symbol.

Use the identification of operators on p. 1011. On a common chart divide each row of transfer factors by its common varying factor, absorbing the nonzero constant $c$ from (1) into the remaining constants $\Delta_{jk}$. This choice uses (4) and the intertwining of the differential action under transfer in IX.1.8. The geometric existence of these identifications is assumed. `inversion` is the composite of (1) and (2) on scalar vectors. Write $b_{ij}=|I|^{-1}\Delta_{ji}^{-1}$. The normalized coefficient $b_{ij}\Delta_{jk}$ is independent of the common row factor.

For each $M,G,j$, `T` indexes the contributing elliptic parameters, `weight` is the endoscopic index and `stable` is the stable operator transported from the auxiliary torus. `row` is their weighted sum $D_j(z)$. `operator` is the linear map given by (6), with entry

$$
 \delta^{G,\mathcal E}_{M,ik}(z)=\sum_j b_{ij}\Delta_{jk}D_j(z).
$$

`Descent J` assumes the following data on this chart.

* The components in `F` separate vectors of functions, with the usual action of matrices on columns.
* `expansion` gives the integral `J` by inversion from individual stable integrals `B` with their outer indices, as on p. 1009.
* `lowerEq` is the stable equation on each branch after transport and grouping by intermediate Levi and projected parameter. The function `Y` is supported on the corresponding fibre. `factor` requires the factorization on p. 1010 whenever that term contributes.
* `transfer` evaluates the inner sum with its own indices by the transferred integral, as on p. 1011. In particular it assumes the transfer identity at the intermediate Levi.

`EndoscopicRadialStatement` gives the endoscopic differential equation and uniqueness in the operator algebra under these assumptions and detection by diagonal orbital integrals. It also gives preservation of membership in any common complex submodule of entries, for instance regular operators on a common regular locus. If all $D_j(z)$ agree, the result is the scalar diagonal with that entry. The theorem concerns the algebraic calculation and leaves the regularity and geometric realizations of the inputs explicit.
