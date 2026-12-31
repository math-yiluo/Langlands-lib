# Local image bounds for contractions

In the ordinary character comparison leading to (6.6) of Arthur, *A stable trace formula I*, §6, pp. 88–89, a level test can couple several places through a height constraint (§3, pp. 38–39). The following auxiliary result prepares a compression of these character integrals one place at a time. A contraction here means a linear map to the space of a local representation, such as the adjoint of a partial tensor map. No bound on its norm is required.

Let $K$ be a subgroup of $G$, $i:D\to K$ a continuous homomorphism and $\rho$ a representation of $D$. For a continuous compactly supported function $f$ on $G$, `localImage` evaluates at $f$ all intertwiners into $\rho$ from the span of left $K$-translates of $f$, restricted along $i$. For finite-dimensional orbit span and admissible $\rho$, `localImage_finite` gives finite dimension by continuity of the restricted matrix coefficients and finiteness of the intertwiner space.

Take a unitary class $\pi$ on $G$ and a measure $\mu$ finite on compact sets and left invariant under $K$. Convolve twice on the right using Haar measure, with arbitrary continuous compactly supported $b,c$. If $l$ intertwines the restricted $D$-action with $\rho$, `mem_localImage` gives

$$l\big(\pi_\mu((f*b)*c)x\big)\in \operatorname{localImage}(f,i,\rho).$$

Indeed the map formed by replacing $f$ with a variable member of its orbit span intertwines. Left translation commutes with the two right convolutions by Haar invariance, and left translation inside the integrated operator acts on its output by invariance of $\mu$. Thus the bound is independent of the two right factors, the measure, the contraction and the input vector. This calculation supplies no assertion of local admissibility or spectral transfer.
