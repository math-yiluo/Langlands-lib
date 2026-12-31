# Local matrix coefficients for a full convolution

This is an auxiliary formula for the ordinary side of the spectral character comparison in Arthur, *A stable trace formula I*, §6, pp. 88–89, (6.6). It uses the level domain with its height condition (§3, pp. 38–39). The proof combines `LevelTensor.trace_grid` with the product measure description in `HeightFibreTrace`.

Fix a tensor realization of the level representation $\pi$ with local models $\tau_v$. For an outside kernel $f$ suppose the spaces `LevelTensor.image` are finite dimensional. With an orthonormal basis $e_{v,j}$ of each such space, `density` is the continuous function
\[
 d_v(t)=\sum_j\langle e_{v,j},\tau_v(t)e_{v,j}\rangle.
\]
Lean takes the standard orthonormal basis of the subspace and regards the vectors as elements of the full local model.

Let $a=(f*b)*f^*$ for any compactly supported continuous $b$ and let $g$ represent a height. With $dy$ the product of the chosen Haar measures on the individual height kernels, `fibre_density` gives
\[
 \operatorname{fibreTrace}_{\pi}(a,g)
 =\int a(gy)\prod_v d_v(g_vy_v)\,dy .
\]
Indeed each diagonal of the integrated operator is an integral of a matrix coefficient. Continuity and the compact support of $a$ give integrability, so the finite sum passes through the integral. Tensor equivariance and multiplicativity of inner products on pure vectors turn the sum over the grid into the product of the local sums. Pulling the integral back along the translated kernel coordinates gives the displayed formula.

For a `Factors.Realization`, `Admissible` requires compact admissibility at every place. `finite_level` also uses the fact that the left translates of each outside factor under its compact subgroup span a finite-dimensional complex vector space. The orbit itself may be infinite. Thus `factor` and `fibre_factor` specialize the formula to all the realized outer kernels. Only the density factors across places. The test $a$ inside the integral may depend jointly on all the variables. This formula does not identify the local diagonals with distribution characters on unrestricted tests.
