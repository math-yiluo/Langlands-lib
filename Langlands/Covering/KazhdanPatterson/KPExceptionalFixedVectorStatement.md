# The unramified exceptional representation has a spherical vector

`KPExceptionalFixedVectorStatement` states the spherical-vector conclusion of
Kazhdan–Patterson Theorem I.2.9(f) with the unramified hypothesis used in its
proof. Let \(F\) be nonarchimedean local with a primitive \(n\)-th root of
unity, \(r,n\geq 1\), and \(|n|_F=1\) for the residue-normalized absolute
value. Use the arithmetic Hilbert symbol \(H\) or its inverse consistently.
The actual parameter-\(c\) cover is formed with `steinbergKPCocycle` from the
central Steinberg kernel and its homomorphism to \(\mu_n(F)\) with root
defects \(H(x,y)^{-1}\). The exponent condition on the coefficients follows
from membership in the roots of unity. The supplied diagonal formula is
that of `steinbergKPCocycle_diagonal` with the Hilbert-symbol interchange law.

## Fixed vector in the longest-element image

Take local splitting data for the full integral subgroup with the diagonal,
permutation and upper-unipotent restrictions of Proposition 0.1.3. Write
\(K^*\) for the lifted compact open subgroup. Let \(P\) be a continuous genuine
inducing datum whose central character \(\omega\) is exceptional, unramified
and normalized. On the simple roots the power pullback is \(|\cdot|_F\), on
the integral diagonal subgroup the power pullback is trivial, and \(\omega\)
is trivial on the ambient center intersected with \(K^*\).

Choose a lift of the longest permutation in \(K^*\). For a Haar measure on
its lifted inversion subgroup and an intertwiner realizing the absolutely
convergent standard integral, the actual image representation in the
Weyl-transported principal series has a nonzero \(K^*\)-fixed subspace. This
is the smooth genuine image `kpPrincipalSeriesIntertwinerImage` from the
exceptional image statement.

## Unramified hypothesis

The proof of part (f) appeals to Proposition I.2.4, which assumes an
unramified normalized character. A degree-one example explains why both
conditions are needed. For \(\mathrm{GL}_2(F)\) with odd residue
characteristic, twist the exceptional data of the trivial representation
by \(\xi\circ\det\), with \(\xi\) a ramified quadratic character. The twist
is trivial on the coroots and on integral scalar matrices since the
latter have square determinant. The exceptional representation is
\(\xi\circ\det\), whose restriction to \(\mathrm{GL}_2(\mathcal O_F)\)
is nontrivial because determinant surjects onto \(\mathcal O_F^\times\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See Theorem I.2.9(f) and its proof, printed pp. 72–73 (PDF pp.
39–40), Proposition I.2.4, p. 63 (PDF p. 30), and the definitions of
unramified and normalized in §I.1, pp. 59–60 (PDF pp. 26–27). The cover and
integral splitting are in §0.1, pp. 38–44 (PDF pp. 5–11).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
