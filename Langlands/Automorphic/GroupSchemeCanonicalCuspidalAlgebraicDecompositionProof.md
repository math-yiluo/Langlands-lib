# The algebraic direct sum of the canonical classical cuspidal image

The theorem `groupSchemeCanonicalCuspidalAlgebraicDecomposition` proves
`GroupSchemeCanonicalCuspidalAlgebraicDecompositionStatement` from the module
`Langlands.Automorphic.GroupSchemeCanonicalCuspidalAlgebraicDecompositionStatement`.
As there, \(S\) is the closed cuspidal subspace
`canonicalFullAEL2CuspidalSubmodule` of \(L^2([G])\) for the canonical measure on
\([G] = A_G G(F) \backslash G(\mathbb A_F)\), \(C \le S\) consists of the classes in
`canonicalCuspidalFormL2Image`, and \((P_i)_{i}\) is an internal Hilbert sum of
\(S\) whose summands are preserved by the canonical right action of
\(G(\mathbb A_F)\). Write \(K_\infty\) for the archimedean part
`K.comap (ofInfinite F G).toMonoidHom` of the given maximal compact subgroup.

## A finite-dimensional stable subspace around each classical vector

Fix \(v \in C\).

1. **Representative.** By `mem_canonicalCuspidalFormL2Image_iff_representative`
   (module `Langlands.Automorphic.GroupSchemeCanonicalFullAEL2ContinuousCuspidalityProof`),
   a class of \(S\) lies in \(C\) exactly when it is the class of
   \(y \mapsto \varphi(y^{\mathrm{out}})\) for a function \(\varphi\) on
   \(G(\mathbb A_F)\) that is automorphic for \(G(F)\), \(K_\infty\) and the matrix
   embedding (`IsAutomorphicFunctionOn`) and left invariant under the canonical
   split-centre subgroup `canonicalSubgroup`. Choose such a \(\varphi\) for \(v\).

2. **Profile data.** The automorphy of \(\varphi\) supplies an open subgroup \(L\)
   of \(G(\mathbb A_F^\infty)\) fixing \(\varphi\) on the right and an ideal \(J\)
   of the centre of the enveloping algebra of cofinite dimension annihilating its
   archimedean slices. Let \(E\) be the span of the \(K_\infty\)-profiles
   \(k \mapsto \varphi(gk)\), \(g \in G(\mathbb A_F)\). By
   `finiteDimensional_span_infiniteSlices` (module
   `Langlands.Global.AdelicFiniteProjectionReduction`), \(E\) is finite
   dimensional, because \(\varphi\) is \(K_\infty\)-finite.

3. **Fixed-profile space.** `groupSchemeCanonicalFixedProfileCuspidalFiniteness`
   (module `Langlands.Automorphic.GroupSchemeCanonicalFixedProfileCuspidalFinitenessProof`)
   applied to \(J\), \(L\) and \(E\) gives a finite-dimensional subspace \(W\) of
   \(L^2([G])\). Its elements are exactly the cuspidal classes represented by
   automorphic functions invariant under the split centre, fixed by \(L\),
   annihilated by \(J\) and with all \(K_\infty\)-profiles in \(E\). Let \(U\) be
   \(W\) viewed inside \(S\). It is finite dimensional and contains \(v\), and the
   converse direction of the representative criterion in step 1 gives
   \(U \le C\).

4. **Stability under the projections.** Let \(w \in U\) with representative
   \(\psi\) as in step 3, and fix an index \(i\). The image \(Q\) of \(P_i\) in
   \(L^2([G])\) is complete and invariant under `canonicalL2RightAction`, because
   \(P_i\) is invariant under the right action on \(S\). The theorem
   `squareIntegrableProjectionAutomorphy` (module
   `Langlands.Global.AdelicSquareIntegrableProjectionAutomorphyProof`) gives that
   the orthogonal projection of \(w\) onto \(Q\) is represented by an automorphic
   function with the same split-centre invariance, level \(L\), ideal \(J\) and
   profile space \(E\). Since \(S \to L^2([G])\) is an isometric inclusion, the
   projection of \(w\) onto \(P_i\) inside \(S\) corresponds to its projection onto
   \(Q\) inside \(L^2([G])\) (`LinearIsometry.map_starProjection`). Hence the
   projection of \(w\) onto \(P_i\) lies in \(U\).

5. **Finite projection formula.** By `Langlands.Analysis.orthogonalHilbertSumFiniteSubmodule`
   (module `Langlands.Representation.Unitary.OrthogonalHilbertSumFiniteSubmoduleProof`),
   a finite-dimensional subspace stable under every summand projection of a
   Hilbert sum has a finite set \(s\) of indices with
   \(\sum_{i \in s} \operatorname{pr}_{P_i} x = x\) for all \(x\) in it. Applied to
   \(U\), this gives the finite sum of projections for \(v\). Since \(U \le C\),
   every projection of \(v\) lies in \(C\).

These two facts are the first two conclusions of the statement.

## The internal direct sum

The private lemma `isInternal_comap_of_finite_projection` concludes. Let
\(A_i\) be \(P_i\) pulled back to \(C\) along its inclusion. Orthogonality of
distinct summands pulls back along the isometric inclusion
(`Submodule.IsOrtho.comap`), so the \(A_i\) form an orthogonal family in \(C\) and
are therefore independent. For \(v \in C\), each projection
\(\operatorname{pr}_{P_i} v\) lies in \(C\) and in \(P_i\), hence in \(A_i\), and
\(v\) is the finite sum of these components. Thus the supremum of the \(A_i\) is
all of \(C\), and `DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top`
gives `DirectSum.IsInternal`.

## Source

The argument is the finite-type step in the number-field case of the proof of
Theorem 9.7.3 in Getz–Hahn, *An Introduction to Automorphic Representations*
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`), after (9.43),
printed pp. 266–267 (PDF pp. 278–279). The book writes the cusp forms as the union
over finite levels \(K^\infty\), cofinite ideals \(J\) and finite sets \(\Xi\) of
\(K_\infty\)-types of the spaces \(\mathcal A_{\mathrm{cusp}}(J,\Xi)^{K^\infty}\).
It shows the corresponding subspace of \(L^2_{\mathrm{cusp}}([G])\) is finite
dimensional by Theorem 6.3.4, and hence equal to the finite sum of its
\(\pi\)-isotypic parts. Here the finite level is \(L\), the ideal is \(J\), and
the finite set of types is replaced by the finite-dimensional profile space \(E\).
The finite dimensionality comes from
`groupSchemeCanonicalFixedProfileCuspidalFiniteness`. The decomposition applies to
any invariant Hilbert sum of \(S\), not only the isotypic one. Specializing it to
the cuspidal isotypic family gives the algebraic decomposition (9.41) on the
classical \(L^2\) image. The October 2026 errata of the book
(`getz-hahn-2024-errata-2026-10`) contain no entry for §9.7.
