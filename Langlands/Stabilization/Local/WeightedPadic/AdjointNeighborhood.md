# Clopen saturated neighborhoods for adjoint descent

Let \(x\in\mathfrak g\) have nonnilpotent adjoint endomorphism, let \(s\) be its semisimple component, and write \(i:\mathfrak h\to\mathfrak g\) for the differential of its group centralizer. Choose an actual representation with injective differential \(d\). The matrix algebra has positive dimension since \(d(x)\ne0\). The identity `tangentMatrix_semisimpleKernel` identifies the semisimple component of \(d(x)\) with \(d(s)\).

`select_lie` pulls the matrix selector back along \(d\). This gives a clopen invariant domain \(D\) in \(\mathfrak g\) and a continuous matrix-valued function \(r\) there. It is polynomial in the differential at each input, with \(r(x)=d(s)\). If \(r(y)=d(z)\), then \(r(g\cdot y)=d(g\cdot z)\).

`neighborhood` uses the sets

\[
 U=\{u:i(u)\in D,\ r(i(u))=d(s)\},\qquad
 \Omega=\{y\in D:r(y)\in d(G\cdot s)\}.
\]

They are closed since \(D\) is closed, \(d\) is a closed embedding and the rational semisimple orbit is closed by `closed_orbit_semisimple_local`. On the centralizer Lie algebra all selected values commute with \(d(s)\), so local rigidity at \(d(s)\) gives openness of \(U\). Equivariance gives stability under the respective groups. It also implies that any group element carrying one slice point to another fixes \(s\), hence comes from the centralizer.

For \(u\in U\), the matrix \(d(s)\) is a polynomial in \(d(i(u))\). Injectivity and the commutator identity imply \(\ker\operatorname{ad}(i(u))\subseteq\ker\operatorname{ad}s\). The second rigidity assertion shows that the kernel and range of \(\operatorname{ad}s\) are disjoint. Now `transverse` and `open_lie_slice` give an open map \(G\times U\to\mathfrak g\).

Its image is exactly \(\Omega\). Indeed, for \(r(y)=d(g\cdot s)\) the translate \(g^{-1}\cdot y\) has selected value \(d(s)\). It commutes with \(s\) because the selected value commutes with the input matrix. It therefore belongs to the image of \(i\) and lifts to \(U\). This gives openness of \(\Omega\), which contains \(x\) by construction.
