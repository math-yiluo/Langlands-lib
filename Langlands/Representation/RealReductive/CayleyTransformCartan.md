# The Cayley transform at a noncompact imaginary root

Let \(\mathfrak h\) be a θ-stable Cartan subalgebra of \(\mathfrak g\) and \(\alpha\) a
noncompact imaginary root of \(\mathfrak h\). This module constructs the algebraic part of the
jump data \((s, H, \Psi, H', \Psi', c_\alpha)\) of Bouaziz (1994, §3.2, printed pp. 579–580):
a normalized root plane of \(\alpha\), the Cayley-transformed Cartan subalgebra
\(\mathfrak h' = \ker\alpha \oplus \mathbb R V\), and the behaviour of the root characters of
\(\mathfrak h'\) at a point of the wall of \(\alpha\). Everything is proved; the module states
no hypothesis.

## Brackets and \({}^0\mathfrak g\)

`lie_mem_lieZeroGroup` shows that every bracket \([X, Y]\) lies in the Lie algebra of
\({}^0G\): it is trace-orthogonal to the split component \(\mathfrak a_G\), because the trace
of \((PQ - QP)Z\) vanishes when \(Z\) commutes with \(P\)
(`regularTrace_commutator_mul_eq_zero`, from `regularTrace_mul_swap` of `CasimirElement`).
`lie_mem_realKAlgebra_of_mem_pSpace` is the identity \([\mathfrak p, \mathfrak p] \subseteq
\mathfrak k\).

## Normalized root planes

`exists_normalizedNoncompactCartanRootPlane_of_isThetaStableCartan` produces
\(T \in \mathfrak h \cap {}^0\mathfrak g\) and \(U, V \in \mathfrak p\) with
\(\operatorname{Im}\alpha(T) = 1\), `IsNoncompactCartanRootPlane α U V` and \([U, V] = T\).
The proof writes a nonzero root vector \(E\) of \(\alpha\), which lies in
\(\mathfrak p_{\mathbb C}\) because \(\alpha\) is noncompact, as \(X + iY\) with
\(X, Y \in \mathfrak p\) (`complexRe_mem_pSpace_of_mem_span`). The root-space equation gives
the rotation relations \([Z, X] = -\operatorname{Im}\alpha(Z) Y\),
\([Z, Y] = \operatorname{Im}\alpha(Z) X\), and \(X \ne 0\). The bracket identity of
`CompactCartanRootPlane` gives \([X, Y] = B(X, X) H_\alpha\) with the coroot vector
\(H_\alpha\). Since \([X, Y] \in \mathfrak k\) and \(B(X, X) > 0\), \(H_\alpha\) is skew, so
\(a = \operatorname{Im}\alpha(H_\alpha) = -B(H_\alpha, H_\alpha) > 0\). With
\(c = (B(X,X)\, a)^{-1/2}\) one takes \(U = cX\), \(V = cY\) and \(T = a^{-1} H_\alpha\), which
lies in \({}^0\mathfrak g\) by `corootVectorInCartanZeroLieAlgebra`.

## The Cayley transform \(\mathfrak h'\)

For a root plane \((U, V)\) of an imaginary root \(\alpha\), `cayleyCartan` is the abelian Lie
subalgebra \(\ker\alpha \oplus \mathbb R V\) (`mem_cayleyCartan`): \(V\) commutes with
\(\ker\alpha\) by the rotation relations. Its dimension is that of \(\mathfrak h\)
(`finrank_cayleyCartan`), since \(V \notin \mathfrak h\) (`not_mem_cartan_right`) and
\(\mathfrak h = \ker\alpha \oplus \mathbb R T_0\) for any \(T_0\) with
\(\operatorname{Im}\alpha(T_0) = 1\). It is stable under \(X \mapsto X^\dagger\), because
\(\alpha(Z^\dagger) = \overline{\alpha(Z)}\) and \(V \in \mathfrak p\). Hence
`isThetaStableCartan_cayleyCartan`: \(\mathfrak h'\) is a θ-stable Cartan subalgebra, by
`isCartanSubalgebra_of_finrank_eq_rank_of_dagger_stable`. Its intersection with
\(\mathfrak p\) is \((\mathfrak h \cap \mathfrak p) \oplus \mathbb R V\), since imaginary roots
vanish on \(\mathfrak h \cap \mathfrak p\); so `splitRank_cayleyCartan` gives split rank one
more than that of \(\mathfrak h\).

`right_mem_cartanZeroLieAlgebra_cayleyCartan` places \(V\) in \(\mathfrak h' \cap
{}^0\mathfrak g\): \(V = [U, T_0]\) is a bracket (`right_mem_lieZeroGroup`).
`cayleyProjection` is the linear map \(\kappa(Y) = Y - \operatorname{Im}\alpha(Y)\, T\) from
\(\mathfrak h \cap {}^0\mathfrak g\) to \(\mathfrak h' \cap {}^0\mathfrak g\), for
\(T \in \mathfrak h \cap {}^0\mathfrak g\) with \(\operatorname{Im}\alpha(T) = 1\);
`coe_cayleyProjection` gives its value in \(\mathbb A\).

## The Cartan subgroups at a point of the wall

`mem_cartanSubgroup_cayleyCartan`: an element \(s\) of the Cartan subgroup of \(\mathfrak h\)
with \(\xi_\alpha(s) = 1\) lies in the Cartan subgroup of \(\mathfrak h'\). It fixes
\(\mathfrak h\), and it fixes the root vector \(1 \otimes U + i \otimes V\)
(`rootPlane_mem_cartanRootSpace`, `complexAdjoint_eq_cartanRootCharacter_smul`), hence \(V\).

`cartanRootCharacter_cayleyCartan_ne_one`: let \(P\) be a positive system for \(\mathfrak h\)
and \(s\) as above with \(\xi_\beta(s) \ne 1\) for the roots \(\beta \in P\) other than
\(\pm\alpha\), and let \(s'\) be the same element as a member of the Cartan subgroup of
\(\mathfrak h'\). Then \(\xi_{\beta'}(s') \ne 1\) for every imaginary root \(\beta'\) of
\(\mathfrak h'\). Suppose \(\xi_{\beta'}(s') = 1\) and let \(E\) be a root vector of
\(\beta'\), so \(\operatorname{Ad}(s) E = E\).

- If \(\beta'\) vanishes on \(\ker\alpha\), it vanishes on \(\mathfrak h'\): an imaginary root
  has \(\operatorname{Re}\beta'(V) = 0\), and \(\operatorname{Im}\beta'(V) = 0\) because
  \(V \in \mathfrak p\) (`cartanRoot_im_eq_zero_of_mem_pSpace`). This contradicts
  \(\beta' \ne 0\).
- Otherwise \(\beta'(Z_0) \ne 0\) for some \(Z_0 \in \ker\alpha\). The joint eigenspace
  \(W\) of \(\operatorname{Ad}(s)\) (eigenvalue \(1\)) and of \(\operatorname{ad}(1 \otimes Y)\),
  \(Y \in \mathfrak h \cap \mathfrak h'\) (eigenvalue \(\beta'(Y)\)), contains \(E\) and is
  preserved by \(\operatorname{ad}(1 \otimes T_0)\). So it contains an eigenvector \(E_1\) of
  \(\operatorname{ad}(1 \otimes T_0)\) with an eigenvalue \(c\). Then \(E_1\) is a root vector of
  \(\mathfrak h\) for \(\gamma = \beta' \circ \pi + \operatorname{Im}\alpha \cdot c\), where
  \(\pi(Y) = Y - \operatorname{Im}\alpha(Y) T_0\) (`cayleyKernelProjection`). Since
  \(\gamma(Z_0) = \beta'(Z_0) \ne 0 = \alpha(Z_0)\), \(\gamma\) is a root other than
  \(\pm\alpha\). The fixed vector \(E_1\) gives \(\xi_\gamma(s) = 1\)
  (`cartanRootCharacter_eq_one_of_fixed`), and then \(\xi_{-\gamma}(s) = 1\) by
  `cartanRootCharacter_neg`. One of \(\pm\gamma\) lies in \(P\), which contradicts the choice
  of \(s\).

The case analysis replaces the Cayley transform \(c_\alpha\) of the literature, which carries
the roots of \(\mathfrak h\) to those of \(\mathfrak h'\) and commutes with \(\operatorname{Ad}(s)\).
`smul_lie_complexLieAlgebra` is the bracket rule \([zX, Y] = z[X, Y]\) on
\(\mathfrak g_{\mathbb C}\), stated on `complexLieAlgebra` so that it rewrites there.
