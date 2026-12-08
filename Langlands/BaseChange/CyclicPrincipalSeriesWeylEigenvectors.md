# Weyl eigenvectors with finite-sign normalization

Let \(z=(z_0,\ldots,z_m)\) be a tuple of nonzero complex inducing
parameters, let \(b\in\mathbb C^\times\), and set \(q=b^2\).
Assume the \(z_i\) are pairwise distinct and \(z_i\ne qz_j\)
for \(i<j\). The coordinate space of functions on the finite Weyl
group has a basis \(e_w\) with
\[
 X_r(z)e_w=z_{w^{-1}(r)}e_w,\qquad
 \sum_v \operatorname{sgn}(v)e_w(v)=(-1)^{\ell(w)}.
\]
Here \(X_r\) is the torus operator built from the finite simple and
rotation coordinate operators, and \(\ell\) is inversion count.

The functional \(\Lambda(x)=\sum_v\operatorname{sgn}(v)x(v)\) takes
value one on the identity coordinate vector. Reindexing by a right
simple transposition shows \(\Lambda T_s^R=-\Lambda\), so
\(\Lambda R_s=-\Lambda\) for the sign-normalized rational operator
where its denominator is nonzero.

For existence the proof needs the denominator condition only on
the inversions of the given \(w\). An adjacent right descent
\(s=(i,j)\) gives \(v=ws\) of length \(\ell(w)-1\). Each inversion of
\(v\) corresponds under \(s\) to an inversion of \(w\) because
the exchanged pair is ascending in \(v\). The eigenvector for
\(v\) with parameters \(z\circ s\) can therefore be transported
by the simple intertwiner to the eigenvector for \(w\) with
parameters \(z\). Torus covariance gives the eigenvalues and the
sign functional gives the normalization. The identity vector
starts the induction.

For linear independence, in a relation on finitely many vectors,
choose two distinct indices and a torus position where their
eigenvalues differ. Subtract the eigenvalue at one index from the
operator at that position and apply it to the relation. This removes
one term while multiplying the coefficient at the other index by
a nonzero scalar. Induction on the support proves independence.
There are as many vectors as coordinates, so they form a basis.
Expanding any joint eigenvector in that basis shows that only the
coefficient at its own index can occur. The sign functional then
makes the displayed normalization unique.

Source. J.-L. Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires: un lemme fondamental*, V.2, torus
and localized generators (printed pp. 866–867), and V.4,
regular Weyl basis and sign normalization (printed pp. 868–870).
[Original paper](https://doi.org/10.4153/CJM-1991-049-5)
