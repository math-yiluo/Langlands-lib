# Central characters and relative cohomology

Let \((\rho,\pi)\) be an irreducible Harish-Chandra module for a pair
\((K,\mathfrak g)\). If \(k\) is central in \(K\) and acts trivially on
\(\mathfrak g\) by the adjoint action, `exists_scalar_of_central` shows
that \(\rho(k)\) is a scalar. The \(K\)-orbit span of a nonzero vector is
finite-dimensional by `HarishChandraPair.IsGKModule`, so its restriction
of \(\rho(k)\) has an eigenvector over \(\mathbb C\). The eigenspace in the
original module is stable under \(K\) by centrality and under
\(\mathfrak g\) by covariance. Irreducibility then makes this eigenspace
the entire module.

For a group homomorphism \(z:Z\to K\) with central image and trivial
adjoint action, the scalar is nonzero at each \(z(a)\) because
\(\rho(z(a))\) is invertible. Multiplicativity of the action and
uniqueness of the scalar give `centralCharacter`, a homomorphism to
\(\mathbb C^\times\). The theorem `centralCharacter_smul` gives its
action on every vector.

`subsingleton_tensorCohomology_of_central_mismatch` uses a central
element with trivial adjoint action at which the two tensor factors act
by scalars \(c\) and \(d\). Equivariance of a relative cochain makes
every value fixed by this element. If \(cd\ne 1\), every value is zero.
Hence the cocycles and their cohomology quotient are zero in all degrees.
