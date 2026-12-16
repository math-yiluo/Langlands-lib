# Polarized specialization and the affine dimension

Ngô's Lemma 7.7.5 in *Le lemme fondamental pour les algèbres de Lie*
(p. 130) uses compatibility of specialization with the polarization
of §7.1.4. `GeometricTateSpecializationStatement` isolates its
implication for the geometric Tate spaces and deduces the direction
of the dimension inequality in §7.1.5.

Take smooth connected commutative groups \(G,H\) of the same dimension
\(d\) over possibly different algebraically closed fields, with
\(\ell\) invertible in both. Think of \(G\) as the special fibre and
\(H\) as the generic fibre. Let \(q:G\to A\) and \(r:H\to B\) be
geometric Chevalley quotients, and write \(V\) for the Tate space
over \(\overline{\mathbf Q}_\ell\). Suppose that \(\omega,\eta\)
are alternating forms on \(V(G),V(H)\) with radicals the respective
affine Tate images and that a linear map
\(\sigma:V(G)\to V(H)\) satisfies
\[
  \eta(\sigma x,\sigma y)=\omega(x,y).
\]

The statement asserts that the affine dimension of \(H\) is at most
that of \(G\). For every linear section \(\beta\) of \(V(q)\), the map
\[
  i=V(r)\circ\sigma\circ\beta:V(A)\longrightarrow V(B)
\]
is injective. `HasStableTateComplement` asks for a complement of its
image that is stable under every pair of actions of a group on \(V(H)\)
and \(V(B)\) for which the first action preserves \(\eta\), the
projection \(V(r)\) is equivariant and the first action fixes
\(\sigma(V(G))\) pointwise.

The complement can be taken to be the orthogonal complement for
the induced pairing on \(V(B)\), independently of the actions.
Injectivity compares the ranks \(2\dim A\) and \(2\dim B\), which
gives the asserted inequality by subtracting the abelian dimensions
from \(d\). Constructing the specialization map on stalks and
verifying its compatibility with the form and Galois action are
separate from this implication.
