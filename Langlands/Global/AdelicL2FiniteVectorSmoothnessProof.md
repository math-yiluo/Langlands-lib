# Archimedean smoothness of finite vectors in `L²([G])`: the proof

In the module `Langlands.Global.AdelicL2FiniteVectorSmoothnessProof`, the theorem
`Langlands.Global.adelicL2FiniteVectorSmoothness` proves
`Langlands.Global.AdelicL2FiniteVectorSmoothnessStatement`, defined in
`Langlands.Global.AdelicL2FiniteVectorSmoothnessStatement`.

## The statement

Let \(G\) be an affine, locally finite-type connected reductive group over a number
field \(F\), smooth of relative dimension \(d\). Write \(A=G(\mathbb A_F)\),
\(A_\infty=G(F_\infty)\) (`InfiniteAdelicGroupPoints F G`) and
\(A_f=G(\mathbb A_F^\infty)\) (`FiniteAdelicGroupPoints F G`), and give \(A_\infty\)
the atlas `smoothChartedSpace F G hsmooth` with model space `smoothModel F d`. Let
\(K\le A\) be a maximal compact subgroup and \(K_\infty\) its preimage under
`ofInfinite`. Let \(R\) be the right regular representation on
\(E=L^2([G])\), the \(L^2\) space of `canonicalMeasure F G` on the canonical quotient
\([G]=A_GG(F)\backslash A\), taken as bounded operators
(`canonicalL2BoundedRightAction`). Let \(V\le E\) be a closed irreducible invariant
subspace (`Langlands.Analysis.IsIrreducibleSubrepresentation`) and \(w\in V\) a finite
vector (`IsCanonicalL2FiniteVector`): the span of \(R(k)w\), \(k\in K_\infty\), is
finite dimensional, and some open subgroup \(L\le A_f\) fixes \(w\). The conclusion
is that the orbit map \(a\mapsto R(\mathrm{ofInfinite}(a))w\), from \(A_\infty\) to the
normed space \(E\), is \(C^\infty\) for the given atlas
(`Langlands.Archimedean.IsSmoothVector`).

## The proof

The proof equips \(A_\infty\) with the Lie group structure
`smoothLieGroup F G hsmooth` belonging to the atlas, and uses `Measure.haar` on
\(A_\infty\).

1. **The zero vector.** If \(w=0\), it lies in the subspace
   `Langlands.Archimedean.smoothVectors` of smooth vectors, which contains zero.
   Assume \(w\neq 0\) from now on.
2. **The restricted representation.** \(V\) is closed in the complete space \(E\),
   hence complete. Since \(V\) is invariant, `restrictAction R V` (from
   `Langlands.TraceFormula.IsotypicTrace`) gives a representation \(\pi\) of \(A\) on
   \(V\) by bounded operators with \(\pi(g)x=R(g)x\). Let \(v\in V\) be \(w\).
   - \(\pi\) is topologically irreducible: \(V\) contains the nonzero vector \(v\),
     and `restrictAction_irreducible` turns the irreducibility clause of
     `IsIrreducibleSubrepresentation` into the absence of nonzero proper closed
     invariant subspaces of \(V\).
   - \(\pi\) preserves norms by `norm_canonicalL2RightAction`, hence inner products,
     by `LinearIsometry.inner_map_map` applied to each \(\pi(g)\).
   - Each orbit \(g\mapsto\pi(g)x\) is continuous, because
     `continuous_canonicalL2RightAction_orbit` makes \(g\mapsto R(g)x\) continuous
     and \(V\) carries the subspace topology.
3. **Transporting the finite-vector conditions.** Let \(W\le V\) be the span of
   \(\pi(k)v\), \(k\in K_\infty\). By `Submodule.map_span`, the inclusion
   \(V\to E\) maps \(W\) onto the span of \(R(k)w\), \(k\in K_\infty\), which is
   finite dimensional by hypothesis. The inclusion is injective, so
   `Submodule.equivMapOfInjective` identifies \(W\) with that image, and \(W\) is
   finite dimensional. The open subgroup \(L\) of the hypothesis fixes \(v\) under
   \(\pi\), since \(\pi(\mathrm{ofFinite}(l))v\) and \(v\) have the same image
   \(R(\mathrm{ofFinite}(l))w=w\) in \(E\).
4. **Smooth compact reproduction.** `isMaximalCompact_comap_ofInfinite` shows that
   \(K_\infty\) is a maximal compact subgroup of \(A_\infty\), and
   `adelicDifferentialCommutator_of_smooth F G hsmooth` supplies
   `AdelicDifferentialCommutator F G hsmooth`, the hypothesis of the reproduction
   theorem that, on \(A_\infty\) with this atlas, the derivative of a smooth function
   along the bracket of two vector fields is the commutator of the two directional
   derivatives (`smoothVectorFieldCommutator`). With steps 2 and 3,
   `exists_archimedean_smooth_convolution_of_adelicFinite` applies to \(\pi\), \(v\),
   \(K_\infty\) and \(L\). It gives a smooth, compactly supported \(h:A_\infty\to\mathbb C\)
   and a vector \(u\in V\) (fixed by \(L\)) with
   \[
   v=\int_{A_\infty}h(x)\,\pi(\mathrm{ofInfinite}(x))u\,dx .
   \]
5. **Gårding smoothing.** The representation \(\pi\circ\mathrm{ofInfinite}\) of
   \(A_\infty\) on \(V\) acts by isometries and has continuous orbits, because
   `ofInfinite` is continuous. `continuous_action_of_isometric_orbits` makes it
   jointly continuous (`IsContinuousRepresentation`). By
   `isSmoothVector_gardingIntegral`, the integral of step 4 is a smooth vector for
   \(\pi\circ\mathrm{ofInfinite}\). Thus \(a\mapsto\pi(\mathrm{ofInfinite}(a))v\) is
   \(C^\infty\) from \(A_\infty\) to \(V\).
6. **Back to \(L^2([G])\).** The inclusion \(V\to E\) is a continuous real-linear
   map (`Submodule.subtypeL`), hence \(C^\infty\). Its composite with the orbit map of
   step 5 is \(a\mapsto R(\mathrm{ofInfinite}(a))w\), so this map is \(C^\infty\), which
   is the conclusion.

## Comparison with the source

The source is Getz–Hahn, *An Introduction to Automorphic Representations, with a view
toward trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`).

- (6.24), printed p. 170 (PDF p. 184), writes \(K=K_\infty K^\infty\) and defines the
  \(K\)-finite vectors of a unitary representation. The finite-vector hypothesis of
  the statement is the corresponding condition on \(w\): finiteness under
  \(K_\infty\) and a fixing open subgroup of \(A_f\).
- In the proof of Theorem 6.6.4, printed p. 172 (PDF p. 186), a discrete automorphic
  representation is viewed inside \(L^2([G])\), and Proposition 4.4.7 is applied to
  show that its \(K\)-finite vectors are smooth. The theorem proved here is that
  step, for a closed irreducible subspace \(V\) of \(L^2([G])\) and smoothness of the
  orbit in the norm of \(L^2([G])\).
- Proposition 4.4.7, printed p. 116 (PDF p. 131), states that
  \(V_{\mathrm{fin}}\le V_{\mathrm{sm}}\) for an admissible Hilbert space
  representation. Its proof, printed p. 118 (PDF p. 133), uses the density of the
  smooth \(K\)-finite vectors and the finite dimensionality of each \(K\)-isotypic
  component. The Lean proof takes a different route, which does not use
  admissibility. Step 4 writes the vector as \(\pi(h)u\) with \(h\) smooth and
  compactly supported. `exists_archimedean_smooth_convolution_of_adelicFinite`
  derives this from the scalar action of the centre of the enveloping algebra on
  smooth vectors of the irreducible representation and a reproducing kernel. This is
  the archimedean step of the proof of Lemma 9.7.2, printed pp. 264–265
  (PDF pp. 276–277). Step 5 is the first assertion of Proposition 4.2.7, printed
  p. 109 (PDF p. 124): \(\pi(f)\varphi\) is smooth for
  \(f\in C_c^\infty(G(F))\).
