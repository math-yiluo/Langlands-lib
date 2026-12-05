# Compact-finite vectors on the weighted ball polynomial space

The homogeneous spaces of `HarrisBallHomogeneous` lie in the closed weighted
polynomial space. The subspace `ballPolynomialDegree W n` pulls the homogeneous
space of degree \(n\) back to this closed space. The degree subspaces are
finite-dimensional when the coefficient space is finite-dimensional, and their
algebraic sum is dense.

The phase \(u=\exp(2\pi i\sqrt{2})\) has norm one and distinct nonnegative
powers. In a nonzero finite-dimensional irreducible coefficient space, the
operator of the phase matrix has an eigenvalue over \(\mathbb C\). Its eigenspace
is invariant under the compact stabilizer because the matrix is central there.
Irreducibility makes the entire space that eigenspace, and the stabilizer
isometry property gives the scalar norm one.

Let the coefficient space be a finite-dimensional complex inner-product space
with a regular Levi action \(T\). The section weight satisfies
\(W(z)=T(\mathrm{ballLeviTrivialization}(z))\). Along a homomorphism into the
compact stabilizer, `ballStabilizerPolynomialAction` gives the action on the
weighted polynomial closure. Suppose some group element maps to
\(\operatorname{diag}(1_r,u)\), where \(|u|=1\) and the nonnegative powers of
\(u\) are pairwise distinct, and \(T(\operatorname{diag}(1_r,u))=\eta I\) for
\(\eta\ne 0\). The formula in `HarrisBallRotation` gives the scalar
\(\eta u^n\) on degree \(n\). The dense sum and the orthogonal projection
identities in `IsometryEigenspaces` identify that degree with the full
eigenspace for \(\eta u^n\).

The orbit span of a compact-finite vector is finite-dimensional and invariant
under the phase operator. Its projections onto the degree spaces vanish
outside the finitely many eigenvalues of the restricted phase operator. This
puts the vector in the algebraic sum of the degrees. Conversely, each degree
is invariant under the compact action because that action commutes with the
phase operator. Each degree therefore lies in the compact-finite space.
