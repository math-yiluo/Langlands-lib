# Compact convolution projections

Let \(K\) be a compact topological group and let \(\mu\) be a finite Borel
measure on \(K\) that is positive on nonempty open sets. A finite-dimensional
complex subspace \(W\) of \(C(K,\mathbb C)\) embeds injectively in
\(L^2(K,\mu)\). `compactL2Projection` is the continuous linear map obtained
by orthogonally projecting onto this image and pulling the result back to
\(W\). It fixes each member of \(W\).

When \(\mu\) is right invariant and \(W\) is stable under right translations,
right translation commutes with the projection. Right invariance makes
translation by \(k^{-1}\) adjoint to translation by \(k\) in the \(L^2\)
pairing. Testing against \(W\) then identifies the two projected vectors.

If \(\mu\) is also invariant under inversion,
`exists_weight_eq_compactL2Projection` gives a continuous weight \(\psi\)
such that the projected function at \(k\) is

\[
  \int_K \psi(x)\, f(x^{-1}k)\,d\mu(x).
\]

Evaluation at the identity defines a continuous functional on the
finite-dimensional \(L^2\) image of \(W\). Its Riesz vector, viewed as a
continuous function \(z\), gives the weight
\(\psi(x)=\overline{z(x^{-1})}\). Right translation gives the formula at
every \(k\) from the identity formula.

This is an auxiliary compact-group calculation for the smoothing step in
Bernstein and Krötz, *Smooth Fréchet Globalizations of Harish-Chandra
Modules*, §12.1.5. It supplies a compact convolution projection from a
finite-dimensional space of continuous functions.
