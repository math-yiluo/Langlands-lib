# Archimedean derivatives and projected unitary restriction

Both results use a central simple unitary division datum of rank \(r+1\)
over a CM extension. Its algebra is finite-dimensional over \(\mathbb Q\),
and its Harris signature charts satisfy \(3 \le r+1\) or have a real
place other than the distinguished one. The rational unitary and
similitude groups are connected reductive and have compact canonical
quotients. The character \(\psi\) of the rational scalar ideles is
continuous and has unit modulus. The unitary summand \(T_0\) is closed
and irreducible.

At a compact open finite level, `clozelFixedProjectedScalarRestriction`
composes the continuous fixed-level restriction with orthogonal projection
to the chosen unitary summand. Its value agrees with the projected
restriction defined on all finite-smooth vectors.

The theorem `hasDerivAt_clozelProjectedFiniteScalarRestriction` concerns the
projected restriction from finite-smooth vectors of a scalar-character
similitude Hilbert space to a closed irreducible unitary summand. Let
\(c(t)\) be a real-parameter curve in the infinite adelic unitary group.
Suppose the orbit of \(w\) along the inclusion of \(c(t)\) into the similitude
group has Hilbert-space derivative \(z\) at zero. If both \(w\) and \(z\)
belong to the finite-smooth scalar-character submodule, the derivative of
the unitary orbit of the projected restriction of \(w\) is the projected
restriction of \(z\).

The proof takes a common compact open subgroup of the finite stabilizers
of \(w\) and \(z\). The infinite and finite adelic factors commute, so
the entire similitude orbit lies in this fixed-level submodule. The
submodule carries the induced norm, and its orbit has the same derivative
by the slope characterization of `HasDerivAt`. The fixed-level restriction
followed by orthogonal projection is continuous and linear. Applying the
chain rule over \(\mathbb R\) and the unitary equivariance of projected
restriction gives the stated derivative.

This is a derived result from the fixed-level restriction and equivariance
in `ClozelFiniteScalarRestriction`. It applies to any curve satisfying the
displayed ambient derivative hypothesis.
