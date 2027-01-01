# The ambient elliptic matrix at a fixed central character

`EllipticMatrix.Statement` isolates the finite matrix argument in the
remark following Mœglin–Waldspurger II, X.3.3, p. 1161, formula (1).
For the geometric expression it uses X.3.2, p. 1154 in the conventions
of `EllipticPairing`. This is the p-adic argument after restriction to
one central character block on cuspidal tests.

Fix a nonarchimedean local field of characteristic zero, a source space,
a triplet and an `EllipticPairing.Family` \(S\). Let \(A\) be its
ambient fixed split component. Choose additive coordinates \(e\) on
the height image with values in a full lattice \(\Lambda\) of a real
vector space. Write \(H(z)\) for the linear height of \(z\in A(F)\)
in these coordinates. The central lattice hypothesis says that some
real basis has the property that an element of \(\Lambda\) has integral
coordinates exactly when it belongs to \(H(A(F))\).

For each of finitely many indices \(i\), take a virtual combination of
tempered twisted representations of the source, all with the same scalar
action \(\chi\) of \(A(F)\), valued in the unit circle. Put
\[
 T_i(s,f)=\sum_k c_{ik}\operatorname{tr}(\tau_{ik,s}(f)),\qquad
 P(f,g;s)=\sum_{i,j}a_{ij}\overline{T_i(s,f)}T_j(s,g).
\]
The trace uses `TemperedOmega.traceAt`, the source Haar measure and
the twist with phase \(\exp(i\langle s,H\rangle)\).
The intended indices come from an elliptic basis. The exact separation
hypothesis here is linear independence of \(T_i(0,\cdot)\) on a set
\(U\) of compact locally constant tests. Membership of the classes
in the cuspidal subspace is required for every test of \(U\), and
\(U\) must be closed under left translation by \(A(F)\).

Assume the following at this block.

* For each listed Levi whose inclusion is an isomorphism the two
  weighted orbital values in `Piece.diff` agree at every listed
  representative on tests in \(U\).
* For \(f,g\in U\), the integral of \(P(f,g;s)\) for additive Haar
  probability on the ambient twist torus equals
  `S.left [f] [g] + S.right [f] [g]`. Thus the geometric side uses the
  signed inverse Weyl orders and the elliptic class measures of \(S\).
* For \(f,g\in U\), \(P(f,g;s)\) is invariant under \(s\mapsto k+s\)
  whenever every phase of height \(H(z)\) is one at \(k\). This
  condition concerns the whole integrand. It accounts for the twists
  preserving the central character. Central translations alone detect
  the Fourier coefficients at heights in \(H(A(F))\).

Then \(P(f,g;s)\) vanishes pointwise for all such pairs and all twists,
and every \(a_{ij}\) is zero. The statement does not construct the
elliptic basis or prove the spectral comparison, the restriction to a
finite block, or the period invariance of its presentation.
