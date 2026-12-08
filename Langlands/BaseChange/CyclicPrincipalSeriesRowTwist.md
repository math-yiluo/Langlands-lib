# Weyl coordinates for a uniform shift of the inducing parameters

Take \(b\in\mathbb C^\times\) and \(q=b^2\). Let \(z_i\in\mathbb C^\times\)
be pairwise distinct with \(z_i\ne qz_j\) for \(i<j\), and let \(a\) be
a permutation such that \(z\circ a^{-1}=\zeta z\). In the common space of
compact evaluation coordinates, the normalized Weyl intertwiner from
\(z\circ a^{-1}\) to \(z\) sends the sign-normalized vector \(e_w\) for
\(z\) to \(e_{wa}\).

The proof uses the covariance of the torus operators under the Weyl
intertwiner. Each torus word contains one rotation operator, so uniformly
scaling the parameters by \(\zeta\) scales each torus operator by the same
scalar. The vector \(e_w\), viewed in the source coordinates, therefore
has eigenvalue \(\zeta z(w^{-1}i)=z((wa)^{-1}i)\) for the \(i\)-th torus
operator. After applying the intertwiner, this is its eigenvalue in the
target. The intertwiner multiplies the sign evaluation by
\((-1)^{\ell(a)}\). The identity
\((-1)^{\ell(wa)}=(-1)^{\ell(w)}(-1)^{\ell(a)}\) follows from the
permutation sign, identified with inversion parity by induction on a right
descent. Uniqueness of the normalized joint eigenvector gives the claimed
right shift. The module also records the scaled rotation covariance on the
common coordinate space.

The calculation is the coordinate form of Waldspurger, *Sur les intégrales
orbitales tordues pour les groupes linéaires, un lemme fondamental*,
V.4(3) and V.5, sign normalization and the cyclic permutation of the
parameters, printed pp. 869–870. For the rectangular parameters of V.5,
the scalar shift is supplied by the inverse row permutation.
