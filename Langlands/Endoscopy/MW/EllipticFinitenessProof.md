# Proof of finiteness for elliptic extensions

`Langlands.Endoscopy.MW.ellipticFinitenessStatement` proves
`EllipticFinitenessStatement`, the finiteness assertion of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.3.3 (3), pp. 61–62, in the common matrix model.

Write \(K\) for the jointly fixed center of the smaller dual group,
\(Z=Z(\widehat G)\) and \(t=zD.s\). Every ambient L-group element
can be written as a dual element times the value of a section in the
smaller datum. Elements of \(K\cap Z\) commute with both matrix
coordinates in this factorization. This proves the assertion about the
denominator.

Choose one witness \((x,E)\) for each class, with \(E.s=xt\).
Every element of \(K\) commutes with \(t\), since it commutes with
both the twisting matrix and \(t\) times the inverse of that matrix.
The resulting parameters commute and are semisimple. The simultaneous
generalized eigenspaces span, and semisimplicity makes their vectors
common eigenvectors. Choose a basis among these vectors. For each
parameter, a matrix belongs to its centralizer exactly when every entry
between basis vectors with different eigenvalues vanishes. The finitely
many relations on the basis therefore give only finitely many possible
centralizers in the full general linear group.

Fix a witness \((x,E)\) for one centralizer. Let \(H\) be the subgroup
of \(K\) commuting with all first coordinates in \(E.\mathrm{group}\).
If \((y,F)\) has the same centralizer, \(x^{-1}y=(E.s)^{-1}F.s\)
commutes with the connected dual centralizer. It also commutes with the
smaller datum since it lies in \(K\). The product description of
\(E.\mathrm{group}\) now gives \(x^{-1}y\in H\).

The identity component of \(H\) lies in the connected dual centralizer
of \(E.s\). As it centralizes the entire datum, ellipticity puts this
component in \(Z\). It remains to show that \(H/(H\cap Z)\) is finite.
The group \(H\) is a closed polynomially defined group, obtained by
intersecting the smaller dual group with matrix centralizers. Each of
its elements commutes with its adjoint because the smaller dual group
is adjoint-stable and the element is central there. By Fuglede's theorem
its adjoint satisfies the same commutation conditions, hence belongs to
\(H\).

The exponential map on the Lie algebra of \(H\) covers a neighborhood
of the identity. Each exponential lies on an exponential line through
the identity in \(H\), so \(H\cap Z\) is open. The quotient is
discrete. Internal polar decomposition writes each element of \(H\)
as a unitary element times a positive definite element of \(H\).
The logarithm of the positive factor belongs to the Lie algebra, so the
factor lies in the identity component. Thus the compact unitary part
surjects onto the discrete quotient, which is finite. Its translated
image in \(K/(K\cap Z)\) contains all the classes with the chosen
centralizer. Taking the finite union proves the claim.
