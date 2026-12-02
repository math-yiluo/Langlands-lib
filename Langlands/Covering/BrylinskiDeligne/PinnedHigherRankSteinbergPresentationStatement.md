# Steinberg's presentation of a pinned group in rank at least two

`Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergPresentationStatement`
states the rank-at-least-two case of Steinberg's Theorem 8(b). It takes a group
scheme `G` over an arbitrary field `k` with affine structure map and a split
pinning `p`. It assumes `IsSimplyConnected G` and at least two simple roots,
expressed by `2 ≤ p.base.support.card`. The condition
`p.base.cartanMatrix.IsIndecomposable` excludes a reindexing into block triangular
form with two nonempty diagonal blocks. Cartan entries vanish symmetrically, so
such a form would be block diagonal and would partition the simple roots into
orthogonal parts. This is the Cartan matrix expression of Steinberg's
orthogonal indecomposability hypothesis.

For every integral `ChevalleyLieData` on the based root datum of `p` and every
Chevalley model `M` for those data over `k`, the proposition asserts that
`pinnedTorusDefectProjection p M .atLeastTwo` is bijective. This homomorphism has
codomain `rationalPoints G`, the group \(G(k)\). It sends each root generator to
the signed Chevalley root point transported to \(G(k)\) by `p.chevalleyIso M`.
It sends each torus word \(h_\alpha(a)\) to the pinned coroot evaluated at
\(a\in k^\times\). See [ChevalleySteinbergProjection](ChevalleySteinbergProjection.md).

The torus-defect quotient in its domain has generators \(x_\alpha(t)\) for roots
\(\alpha\) and \(t\in k\), with the following relations.

- (A) Root additivity gives \(x_\alpha(s+t)=x_\alpha(s)x_\alpha(t)\).
- (B) For \(\beta\ne-\alpha\), the commutator of \(x_\alpha(s)\) and
  \(x_\beta(t)\) is the ordered product of terms
  \(x_{i\alpha+j\beta}(c_{ij}s^it^j)\) at roots \(i\alpha+j\beta\) with
  \(i,j>0\). The coefficients are those of the integral Chevalley
  commutator formula in the signed root coordinates.
- (C) The torus word \(h_\alpha(a)=w_\alpha(a)w_\alpha(-1)\) is multiplicative
  in \(a\in k^\times\), where
  \(w_\alpha(a)=x_\alpha(a)x_{-\alpha}(-a^{-1})x_\alpha(a)\).

Steinberg's universal Chevalley group uses the full weight lattice \(L_1\)
as the character lattice. This is the simply connected root datum, in which
the simple coroots form a basis of the cocharacter lattice. Evaluating
against the dual fundamental weights gives the independence of the simple
coroot coordinates used in the proof of Theorem 8(b).

## Source

Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, Chapter 6, Theorem
8(b) and its proof, printed pp. 43–45 (PDF pp. 56–58). For the universal group
and its torus coordinates, see Chapter 3, Lemmas 27–28 and the definition of
the universal group, printed pp. 29–30 (PDF pp. 42–43). The registered source
is `steinberg-2016-lectures-chevalley-groups`, SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
