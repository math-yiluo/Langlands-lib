# Proof of the components of the fixed torus in a matching diagram

The theorem `diagramTorusComponents` in this module proves
[`DiagramTorusComponentsStatement`](DiagramTorusComponents.md) at the
universe levels `u, v, l`. See the statement page for the notation: \(K\)
is the separable closure of the local field \(F\), \(A\) the coefficient
algebra `CommAlgCat.of F K`, \(\eta = \texttt{T.base}\),
\(N = \texttt{T.N}\), \(I = \texttt{T.I} = C \sqcup N\),
\(s\) the map of geometric points of the stable torus \(S\), \(W\) the image
of the neutral fixed torus and \(C\) the fixed center
`twistCenter (B.ad η)`. Since \(F\) has characteristic zero, \(K\) is
algebraically closed.

The proof separates a purely group-theoretic core from seven inputs about
the geometric points, each proved as a lemma in the namespace
`Langlands.Endoscopy.Weighted.DiagramTorusComponents`. Facts about group
schemes over \(F\) are proved first over \(K\) for the base changed groups and
transported to the \(A\)-points along
`GaloisPointComparison.baseChangeCoeffEquiv`, which identifies \(A\)-points
of a group scheme over \(F\) with \(K\)-points of its base change compatibly
with homomorphisms (`GaloisPointComparison.baseChangeCoeffEquiv_map`).

## The group-theoretic core

Section `Group` works in an arbitrary twisted space `B` over a group \(G\).
Writing \(g p\) for `B.left g p`, `conj_left_eq` computes the conjugate of
\(g p\) by \(x\) as \((x^{-1} g\,\mathrm{ad}_p(x))\,p\); hence \(x\) centralizes
\(g p\) exactly when \(x^{-1} g\,\mathrm{ad}_p(x) = g\)
(`mem_centralizer_left_iff`), and \(x\) centralizes \(p\) exactly when
\(\mathrm{ad}_p(x) = x\) (`mem_centralizer_iff`).

The theorem `core` takes a point \(\eta\) and subgroups \(R, W, N\) of \(G\)
such that

1. \(R\) is commutative, \(W \le R\), \(W \le N\) and \(N\) centralizes
   \(\eta\);
2. every element commuting with all of \(W\) lies in \(R\);
3. \(C \cap N \le W\), where \(C\) is the fixed center of \(\mathrm{ad}_\eta\);
4. \(N\) has finite (nonzero) relative index in \(C \sqcup N\);
5. \(W\) has all roots (`HasAllRoots`);
6. every \(x \in R\) centralizing \(\eta\) has the form \(c w\) with \(c \in C\)
   and \(w \in W\).

It concludes \(R \cap Z(\eta) = C \sqcup W\) and, for every \(g \in R\) with
commutative centralizer \(Z(g\eta)\), all the assertions of the statement
about \(Z(g\eta)\) and stabilizers. The argument:

- \(C\) is central, so it commutes with \(W\) and lies in \(R\) by (2); with
  (1) this gives \(C \sqcup W \le R \cap Z(\eta)\), and (6) gives the reverse
  inclusion.
- For \(x \in R \cap Z(\eta)\) the equation of
  `mem_centralizer_left_iff` reads \(x^{-1} g x = g\), true since \(R\) is
  commutative; so \(R \cap Z(\eta) \le Z(g\eta)\), in particular
  \(W \le Z(g\eta)\). Conversely, an element \(x\) of the commutative group
  \(Z(g\eta)\) commutes with \(W\), so lies in \(R\) by (2); then \(x\) commutes
  with \(g\) and the same equation becomes \(\mathrm{ad}_\eta(x) = x\). Hence
  \(Z(g\eta) = R \cap Z(\eta) = C \sqcup W\), which lies in \(C \sqcup N = I\).
- Since \(C\) is central, elements of \(C \sqcup W\) are products \(c w\)
  (`mem_sup_of_le_center`). If \(c w \in N\) then \(c \in C \cap N \le W\) by
  (3); so \(Z(g\eta) \cap N = W\).
- The relative index of \(W = Z(g\eta) \cap N\) in \(Z(g\eta)\) equals that of
  \(N\) in \(Z(g\eta)\), which is nonzero by (4) because \(Z(g\eta) \le I\).
  With \(W \le Z(g\eta)\) and (5) this is `IsGeometricTorusPart B (g η) W`.
- Let \(\exp\) be equivariant, injective on a set \(U\) containing the orbit
  of \(z\), with \(\exp z = g\). An element \(h \in N\) centralizes \(\eta\), so
  it centralizes \(g\eta\) exactly when \(h g h^{-1} = g\). Since
  \(\exp(h z) = h g h^{-1}\), this follows from \(h z = z\), and conversely
  implies \(h z = z\) by injectivity on \(U\). So the stabilizer of \(z\) meets
  \(N\) in \(Z(g\eta) \cap N = W\), which has all roots by (5).

The lemma `exists_twistCenter_of_mul_inv` reduces (6) to a weaker form: if
\(x\) centralizes \(\eta\), \(w \in W\) and \(x w^{-1}\) is central, then
\(c = x w^{-1}\) is fixed by \(\mathrm{ad}_\eta\) (both factors are), so
\(c \in C\) and \(c^{-1} x = w \in W\).

## Geometric points over an algebraically closed field

Section `Geometric` works with \(K\)-points over a separably or
algebraically closed field \(K\).

- `mem_torusCentralizer_of_commute`: a \(K\)-point \(y\) commuting with all
  \(K\)-points of a split torus \(t\) lies in the torus centralizer of \(t\).
  The torus is smooth, hence reduced, and its \(K\)-points are dense
  (`hasDenseRationalPoints_of_smooth_of_isSepClosed`), so the homomorphisms
  \(t\) and \(t\) followed by conjugation by \(y\), which agree on \(K\)-points,
  are equal (`hom_ext_of_denseRationalPoints`);
  `mem_torusCentralizer_base_iff` concludes.
- `mem_range_of_mem_center`: a central \(K\)-point of a connected reductive
  group lies in every maximal torus. `infiniteFieldCenterComparison`
  identifies the \(K\)-points of the scheme center with the center of the
  group of \(K\)-points, and `splitRootKernelCenter` describes the former
  as the images of the points of the split maximal torus killed by every
  root.
- `exists_pow_eq_unit`: units of \(K\) have \(m\)-th roots for every \(m > 0\).

## Roots in groups of homomorphisms

Section `Lattice` is elementary algebra. A commutative group in which every
element has an \(n\)-th root for every \(n > 0\) is a divisible, hence
injective, \(\mathbb Z\)-module (`baer_of_roots`, via
`Module.Baer.of_divisible`). Consequently a homomorphism from a lattice into
such a group may take prescribed values on a linearly independent family
(`exists_hom_of_linearIndependent`, extending from the span), and every
homomorphism \(\varphi\) from a free lattice into it has an \(n\)-th root
\(\psi\), \(\psi^n = \varphi\) (`exists_hom_pow_eq`, extending along the
injective multiplication by \(n\)). Since the \(K\)-points of a split torus are
the homomorphisms from its free character lattice to \(K^\times\)
(`characterLattice.pointCharacters_bijective`,
`TorusSurjectionIsogenySection.characterLattice_free_finite`), every
\(K\)-point of a split torus has all roots (`exists_pow_eq_point`).

## The pinned norm

Section `Pinning` proves the splitting (6) over \(K\).

- `pointCharacters_root_of_simpleRoots`, `mem_center_of_simpleRoots`: a point
  of the pinned torus at which every simple root takes the value \(1\) is
  killed by every root, since roots lie in the integral span of the simple
  roots, and so is central by `splitRootKernelCenter`.
- `exists_norm_mem_center`: let \(\theta\) be a pinned automorphism, \(t_\theta\)
  its action on \(K\)-points of the pinned torus, \(m > 0\), and \(x\) a
  \(t_\theta\)-fixed point. Choose an \(m\)-th root \(\rho(u)\) of every unit
  \(u\) of \(K\). By linear independence of the simple roots there is a point
  \(y\) with \(a(y) = \rho(a(x))\) for every simple root \(a\). Since \(\theta\)
  permutes the simple roots and fixes \(x\), the values \(a(x)\) are constant on
  \(\theta\)-orbits, and induction gives \(a(t_\theta^k y) = \rho(a(x))\) for all
  \(k\) and all simple \(a\). Hence every simple root takes the value
  \(a(x)^{-1}\rho(a(x))^m = 1\) at \(x^{-1}\prod_{k<m} t_\theta^k y\), which is
  therefore central.
- `exists_norm_prod`: for an endomorphism \(\beta\) of a commutative group
  scheme \(T\) lifting an automorphism \(\alpha\) with \(\alpha^m = 1\) along a
  monomorphism, the sum \(\mathrm{Nm} = \sum_{k<m}\beta^k\) in the additive
  group of endomorphisms satisfies \(\mathrm{Nm}\,\beta = \mathrm{Nm}\) (because
  \(\beta^m = 1\)) and acts on \(K\)-points as the product of the
  \(\beta\)-iterates.
- `exists_mul_inv_mem_center`: let \(e\) identify the stable torus \(S\) with
  the pinned torus so that \(e\) followed by the inclusion is \(s\) followed by
  conjugation by a point \(g\), and \(e\) intertwines \(\beta\) with the torus
  part of \(\theta\). For a \(\beta\)-fixed point \(y\) of \(S\), the point
  \(e(y)\) is \(\theta\)-fixed; `exists_norm_mem_center` gives \(y'\), and
  \(N_0 = \mathrm{Nm}(e^{-1} y')\) satisfies \(e(N_0) = \prod_{k<m}t_\theta^k y'\).
  As \(\mathrm{Nm}\) is fixed by \(\beta\) and \(S\) is connected,
  `TwistCentralLifts.map_mem_range_of_stable` puts \(s(N_0)\) in the image of
  the neutral fixed torus \(w\). Conjugating by \(g\) carries
  \(s(y^{-1}N_0)\) to the central point \(e(y)^{-1}\prod_k t_\theta^k y'\) of the
  pinned torus, so \(s(y)\,s(N_0)^{-1}\) is central (`mem_center_of_conj_mem`).
- `groupHom_trans_torusIso`: if \(c\) identifies a torus \(t\) of \(G\) with the
  pinned torus, \(\theta\) lies over \(\theta_G\) with
  \(t\,\theta_G = \alpha\,t\), and \(c'\) intertwines \(\beta\) with \(\alpha\),
  then \(c' c\) intertwines \(\beta\) with the torus part of \(\theta\).

## Transport to the points over \(A\)

Section `Transport` states the inputs for group schemes over \(F\) and their
\(A\)-points, and proves each by applying the corresponding \(K\)-lemma to
the base change and transporting along
`GaloisPointComparison.baseChangeCoeffEquiv`.

- `mem_range_of_commute_affine`: if the torus centralizer of \(w s\) is
  represented by \(s\), an \(A\)-point commuting with the image of \(w s\) lies
  in the image of \(s\). The base changed torus is split over \(K\)
  (`IsTorus.baseChange`, `toriAreSplit_of_isSepClosed`), and representation
  of the centralizer is stable under base change
  (`torusCentralizer_baseChange`, `SubgroupFunctor.IsRepresentedBy.baseChange`).
- `mem_range_of_mem_center_affine`: for a monomorphism \(i : D \to G\) from a
  connected reductive \(D\) and a maximal torus \(a\) of \(D\), a point \(d\)
  with \(i(d)\) central lies in the image of \(a\); indeed \(d\) is central in
  \(D\) because \(i\) is injective on points, and \(a\) stays maximal after
  base change (`maximalTorusBaseChangeForward`).
- `hasAllRoots_range_affine`: the image of the \(A\)-points of a torus under
  any homomorphism has all roots, by `exists_pow_eq_point`.
- `exists_mul_inv_mem_center_affine`: the transported form of
  `exists_mul_inv_mem_center`, for a maximal torus \(s\) stable under an
  automorphism \(\alpha\) of finite order through \(\beta\), using
  `IsConnectedFixed.baseChange` for the neutral fixed torus.

## Assembly

Section `Diagram` checks the hypotheses of `core` for \(R = s(S)\), \(W\),
\(N\) and \(\eta\) in the data of `DiagramUnramified`. The automorphism
\(\mathrm{ad}_\eta\) acts on points as \(\alpha = \texttt{T.α}\) (`T.action`).

- \(R\) is commutative because \(S\) is, and \(W \le R\) because \(W\) is the
  image of \(w\) followed by \(s\).
- `fixedTorus_le_N`: \(W \le N\) by the square `Q.torus.square`, which factors
  \(w s\) through the inclusion \(i\) of the connected centralizer.
- `N_le_centralizer`: \(N \le Z(\eta)\), since \(i\) followed by \(\alpha\) is
  \(i\) (`IsConnectedFixed.comp_eq` for `T.neutral`).
- Hypothesis (2) is `mem_range_of_commute_affine` with
  `Q.torus.centralizer`.
- `twistCenter_inf_N_le`: (3) is `mem_range_of_mem_center_affine` for the
  connected reductive centralizer (`Q.point.red`) and its maximal torus
  (`Q.torus.maximal`).
- `relIndex_N_ne_zero`: (4) is the finiteness of \(I/N\) from
  `twistCentralLifts`, applied with the residue characteristic
  (`CharZeroLocalField.residueChar_prime`) and the tameness data of \(T\).
- (5) is `hasAllRoots_range_affine`, as the neutral fixed torus is a torus.
- `exists_twistCenter_mul_mem`: (6). The hypothesis `D.HasPinning` gives a
  pinning \(p\) of the base change of \(G\), a pinned automorphism \(\theta\)
  over the base change of `D.θ`, and an identification \(c\) of the base
  changed reference torus with the pinned torus. With the conjugation
  `Q.pair.conjG` by \(g_0\) and the isomorphism `Q.pair.c`, this gives the
  inputs of `exists_mul_inv_mem_center_affine`; `groupHom_trans_torusIso`,
  with `D.restrict` and `Q.intertwine`, gives the intertwining with \(\theta\).
  A point \(s(y)\) centralizing \(\eta\) is fixed by \(\alpha\), so \(y\) is fixed
  by \(\beta\) since \(s\beta = \alpha s\) (`Q.point.restrict`) and \(s\) is injective
  on points. Finally `exists_twistCenter_of_mul_inv` produces the factor
  \(c \in C\).

The main theorem applies `core` to these inputs and specializes its second
conclusion to \(g = s(a)\).
