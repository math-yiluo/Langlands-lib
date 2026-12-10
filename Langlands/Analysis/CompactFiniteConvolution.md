# Finite-rank convolution fixing a compact-finite function

For a compact topological group \(K\), a finite Borel measure \(\mu\), and a
complex Banach space \(E\), `compactLeftConvolution` is the continuous
linear operator on \(C(K,E)\) given by

\[
  P_\psi f(k)=\int_K \psi(x)\,f(x^{-1}k)\,d\mu(x).
\]

The Bochner integral exists by continuity on the compact group. The
operator norm is bounded by \(\int_K|\psi|\,d\mu\) since left translation
is a supremum-norm isometry. `compactLeftConvolutionCLM` also makes the
dependence on \(\psi\) continuous linear in operator norm. Linearity
follows by evaluating the integrals at each \(k\), and the bound
\(\|P_\psi f\|_\infty \leq
\mu(K)\|\psi\|_\infty\|f\|_\infty\) follows from the pointwise integrand
bound. The operator preserves right covariance
\(f(km)=Af(k)\) for any fixed \(m\in K\) and continuous linear operator
\(A\) on \(E\).

Suppose \(E\) is finite-dimensional, \(\mu\) is positive on nonempty open
sets and invariant under right translation and inversion, and \(s\) has
finite-dimensional left translation span \(O\). Then
`exists_compactLeftConvolution_projection` gives a continuous weight
\(\psi\) for which \(P_\psi\) is a finite-rank idempotent and \(P_\psi s=s\).

The proof uses the scalar space of coefficients
\(k\mapsto\ell(x\mapsto s(kx))\) for \(\ell\in O^*\).
Right translation of a coefficient by \(a\) precomposes \(\ell\) with the
pullback \(f(x)\mapsto f(ax)\), so the coefficient space is right-translation
invariant. It contains each scalar coordinate of \(s\) by evaluation at
the identity. `exists_weight_eq_compactL2Projection` supplies a single
scalar weight projecting onto that space. Each coordinate of \(P_\psi f\)
is the corresponding scalar projection. The coordinates separate points
and embed the range of \(P_\psi\) in a finite product of the scalar space.

This construction supplies a finite-dimensional range for the exact
smoothing step in Bernstein and Krötz, *Smooth Fréchet Globalizations of
Harish-Chandra Modules*, §12.1.5.
