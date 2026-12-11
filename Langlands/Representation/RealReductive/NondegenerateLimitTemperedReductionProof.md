# Reduction of the temperedness of nondegenerate limits to the connected case

The theorem `nondegenerateLimitTemperedReduction` proves
`NondegenerateLimitTemperedReductionStatement`: the connected case
`ConnectedNondegenerateLimitTemperedStatement` implies
`NondegenerateLimitTemperedStatement`. The passage from the identity component
to the whole group uses only the decomposition in `IsNondegenerateLimit`, the
unitarity of \(\delta\), and the structure of \(H\) relative to its identity
component given by `compactCartanIdentityComponent`.

## Auxiliary lemmas

In the namespace `Langlands.RealReductive.NondegenerateLimitTempered`:

* `mem_kFiniteVectors_of_intertwining`: if a linear map \(M\) satisfies
  \(\rho'(k)M = M\rho(f(k))\) for \(k\in K'\) and \(f(K')\subseteq K\), then
  \(M\) maps \(K\)-finite vectors of \(\rho\) to \(K'\)-finite vectors of
  \(\rho'\): the span of the \(K'\)-orbit of \(Mx\) lies in the image under
  \(M\) of the span of the \(K\)-orbit of \(x\).
* `apply_mem_kFiniteVectors`: \(K\)-finite vectors are stable under \(K\).
* `exists_components`: an internal direct sum of finitely many submodules
  \(V_j\) has linear component maps \(P_j\) with values in \(V_j\) and
  \(\sum_j P_jx=x\), and \(P_j\) commutes with every linear map preserving all
  \(V_i\) (by uniqueness of the decomposition, through
  `DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem` and `..._of_mem_ne`).
* `inner_action_eq_inner_action_inv`: for unitary \(\delta\),
  \(\langle a,\delta(g)b\rangle=\langle\delta(g^{-1})a,b\rangle\).
* `starProjection_action`: for unitary \(\delta\), the orthogonal projection
  onto a closed subspace invariant under a subgroup commutes with the operators
  of that subgroup (the orthogonal complement is invariant as well).
* `memLp_finset_sum_measure`: a function in \(L^p\) of finitely many measures is
  in \(L^p\) of their sum.

## The proof

Write \(H^{\circ}\) for the identity component, \(S\) for
`R.identityComponent`, \(K\) for `R.maximalCompact` and \({}^{0}H\) for
`R.zeroGroup`. Let \(\delta\) be unitary with
`IsNondegenerateLimit`: its space is an internal direct sum of closed
\(H^{\circ}\)-invariant subspaces \(V_1,\dots,V_n\), each carrying a limit of
discrete series \(\delta_j\) of \(H^{\circ}\) (the restriction
`δ.subrepresentation`) with nondegenerate data.

1. *Unitarity on \({}^{0}H\)* is immediate from unitarity of \(\delta\).
2. *No constituents.* If \(n=0\), every vector is \(0\) and every coefficient
   vanishes.
3. *The compact Cartan subalgebra.* Otherwise the data of one \(V_j\) give a
   compact Cartan subalgebra of \(S\), hence one of \(R\)
   (`compactCartanIdentityComponent`). So the central split Lie subspace of
   \(R\) is zero (`lieSplitComponent_eq_bot_of_isCompactCartan`), the identity
   component lies in \({}^{0}H\)
   (`connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot`), and the
   norm-one group of the connected group \(S\) is all of \(H^{\circ}\)
   (`zeroGroup_eq_top_of_isCompactCartan`).
4. *Measures.* The inclusion \(\iota\colon{}^{0}S\to{}^{0}H\) is an open
   embedding: it is an embedding through the subtype maps, and its range is the
   preimage of the open subgroup \(H^{\circ}\). The pullback \(\nu\) of the Haar
   measure \(\mu\) along \(\iota\) is a Haar measure
   (`Measure.IsHaarMeasure.comap`), and its pushforward is the restriction of
   \(\mu\) to the range of \(\iota\).
5. *The constituents are tempered.* Each \(\delta_j\) is unitary, so the
   connected case gives `IsTempered S δ_j ν`.
6. *Coefficients on \(H^{\circ}\).* Let \(P_j\) be the direct-sum components
   and \(Q_j\) the orthogonal projections onto \(V_j\). For \(g\in H^{\circ}\),
   \[
     \langle v,\delta(g)w\rangle=\sum_j\langle Q_jv,\delta_j(g)P_jw\rangle,
   \]
   because \(w=\sum_jP_jw\), \(\delta(g)P_jw\in V_j\), and
   \(\langle v,y\rangle=\langle Q_jv,y\rangle\) for \(y\in V_j\). Both
   \(P_j\) (by `exists_components`) and \(Q_j\) (by `starProjection_action`)
   commute with \(\delta(k)\) for \(k\in H^{\circ}\), and the maximal compact
   subgroup of \(S\) is the preimage of \(K\) (`compactCartanIdentityComponent`).
   So \(Q_jv\) and \(P_jw\) are \(K\cap H^{\circ}\)-finite when \(v\), \(w\) are
   \(K\)-finite (`mem_kFiniteVectors_of_intertwining`). By step 5 every term is
   in \(L^p(\nu)\) for \(p>2\); transporting along \(\iota\), the coefficient of
   \(\delta\) is in \(L^p\) of \(\mu\) restricted to \(H^{\circ}\).
7. *The other cosets.* `compactCartanIdentityComponent` gives finitely many
   cosets of \(H^{\circ}\), each with a representative \(k_q\in K\subseteq
   {}^{0}H\) (`maximalCompact_le_zeroGroup`). The set \(s_q\) of
   \(z\in{}^{0}H\) with \(k_q^{-1}z\in H^{\circ}\) is the left translate by
   \(k_q\) of \(H^{\circ}\); left invariance of \(\mu\) identifies
   \(\mu|_{s_q}\) with the pushforward of \(\mu|_{H^{\circ}}\) under
   \(y\mapsto k_qy\). The translated coefficient is
   \(\langle v,\delta(k_qy)w\rangle=\langle\delta(k_q^{-1})v,\delta(y)w\rangle\),
   a coefficient of the \(K\)-finite vector \(\delta(k_q^{-1})v\), so step 6
   puts the coefficient in \(L^p(\mu|_{s_q})\).
8. *Assembly.* The sets \(s_q\) cover \({}^{0}H\), so \(\mu\le\sum_q\mu|_{s_q}\)
   (`Measure.restrict_iUnion_le`); the coefficient is in \(L^p\) of the finite
   sum, hence of \(\mu\).
