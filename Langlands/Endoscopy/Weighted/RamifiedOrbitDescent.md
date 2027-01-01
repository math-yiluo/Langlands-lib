# Descent of integral Lie transporters

This module applies the inertia correction of `InertiaTransportLimit` to the geometric part of the order-one comparison in Halleck-Dubé, Lemma 16.20, pp. 158–159.

For rational Lie vectors $y,x$, `RamifiedTransport M Q y x k` asks that $k$ be integral for the geometric model, fixed by every inertia element fixing the root value of $Q$, and carry $y$ to $x$ under the geometric adjoint action. The group scheme is affine and locally of finite type over the local field for the descent theorem.

`isClosed_extend_stabilizer` identifies the geometric stabilizer of $x$ with the image on points of a closed subgroup scheme representing the Lie centralizer. That image is closed in the spectral topology. Since both vectors are rational, $k(\tau k)^{-1}$ stabilizes $x$ for every inertia element $\tau$. In odd positive characteristic, `RamifiedTransport.descend` corrects $k$ on the left by an integral element of this stabilizer to make it invariant under inertia. The fixed point descends to the maximal unramified extension. The geometric comparisons for integral points and the adjoint action give integrality and the transporter equation over that extension.

`unramifiedIntegralOrbit_of_ramified` applies this to each integral rational member of the geometric orbit of an integral $y$, assuming the existence of the indicated transporters over a common ramified root stage.
