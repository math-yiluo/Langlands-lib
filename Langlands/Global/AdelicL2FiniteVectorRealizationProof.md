# Linearity and operator covariance of the automorphic realization: the proof

In the module `Langlands.Global.AdelicL2FiniteVectorRealizationProof`, the theorem
`Langlands.Global.adelicL2FiniteVectorRealization` proves
`Langlands.Global.AdelicL2FiniteVectorRealizationStatement`, defined in
`Langlands.Global.AdelicL2FiniteVectorRealizationStatement`.

## The statement

Let \(G\) be an affine connected reductive group over a number field \(F\), smooth of
relative dimension \(d\). Write \(A=G(\mathbb A_F)\), \(A_\infty=G(F_\infty)\)
(`InfiniteAdelicGroupPoints F G`) and \(A_f=G(\mathbb A_F^\infty)\)
(`FiniteAdelicGroupPoints F G`), and give \(A_\infty\) the atlas
`smoothChartedSpace F G hsmooth`. Let \(K\le A\) be a maximal compact subgroup,
\(K_\infty\) its preimage under `ofInfinite`, and `rho` a closed matrix
realization of \(G\), which enters the moderate growth condition. Let \(R\) be the
right regular representation on \(E=L^2([G])\), the \(L^2\) space of
`canonicalMeasure F G` on the canonical quotient \([G]=A_GG(F)\backslash A\), and let
\(\Gamma=A_GG(F)\) (`canonicalRationalSubgroup F G`). Let \(V\le E\) be a closed
irreducible invariant subspace (`Langlands.Analysis.IsIrreducibleSubrepresentation`)
and
\[
W=V\cap E_{\mathrm{fin}},
\]
where \(E_{\mathrm{fin}}\) (`canonicalL2FiniteSubmodule hG K`) consists of the vectors
whose \(K_\infty\)-translates span a finite-dimensional space and which some open
subgroup of \(A_f\) fixes. Let \(S\) be `FinitePlotSmoothRationalFunctions F G`, the
space of continuous \(G(F)\)-invariant functions on \(A\) whose infinite slices are
plot-smooth and which are fixed by an open subgroup of \(A_f\). It carries the right
translation action `finitePlotSmoothRightAction` of \(A\) and the enveloping action
`actualAdelicEnvelopingAction`.

The statement asks for an injective complex-linear map \(j:W\to S\) such that, for
every \(w\in W\), the function \(\varphi_w\) underlying \(j(w)\)

- is an automorphic function for \(G(F)\), \(K_\infty\) and `rho`
  (`IsAutomorphicFunctionOn`),
- is left invariant under \(\Gamma\), and
- represents \(w\): \(w(q)=\varphi_w(\bar q)\) for almost every \(q\in[G]\), where
  \(\bar q\in A\) is the chosen representative `q.out`.

It also asks for covariance. For \(k\in K_\infty\) and for \(b\in A_f\), the vectors
\(R(\mathrm{ofInfinite}(k))w\) and \(R(\mathrm{ofFinite}(b))w\) lie in \(W\), and \(j\)
sends them to the corresponding right translates of \(j(w)\). For an element \(D\) of
the complex enveloping algebra (`AdelicEnvelopingAlgebra F G hsmooth`), \(w\) is a
smooth vector for \(\sigma=R\circ\mathrm{ofInfinite}\), its derivative
\(D\cdot w\) (`SmoothVectorEnveloping.envelopingAction`) lies in \(W\), and
\(j(D\cdot w)\) is the enveloping derivative of \(j(w)\).

## The proof

1. **A representative of each finite vector.** For \(w\in W\),
   `mem_canonicalL2FiniteSubmodule` turns membership in \(E_{\mathrm{fin}}\) into
   `IsCanonicalL2FiniteVector hG K w`. The theorem
   `irreducibleSubrepresentationFiniteVectorAutomorphy` then gives
   \(\varphi:A\to\mathbb C\) that is an automorphic function for \(G(F)\), \(K_\infty\)
   and `rho`, is left invariant under the split centre \(A_G\)
   (`canonicalSubgroup F G`), and represents \(w\) almost everywhere. Its
   \(G(F)\)-invariance and smoothness (`IsAdelicSmoothFunction`, the first two clauses
   of `IsAutomorphicFunctionOn`) let `ofRationalSmoothFunction` view \(\varphi\) as an
   element of \(S\) whose underlying function is \(\varphi\) itself.
   `LeftCosetSpace.invariant_sup` combines the two left invariances into invariance
   under \(A_G\sqcup G(F)=\Gamma\). The proof chooses such an element
   \(r(w)\in S\) for every \(w\) with `Classical.choose`.
2. **Uniqueness of the representative.** Let \(f\in S\) be left invariant under
   \(\Gamma\) and represent \(w\) almost everywhere. Then \(f\) and \(r(w)\) are
   continuous, left \(\Gamma\)-invariant, and agree at \(\bar q\) for almost every
   \(q\in[G]\). By `eq_of_ae_eq_out` they are equal as functions on \(A\). The proof
   of that lemma descends both functions to continuous functions on \([G]\), which
   agree almost everywhere and therefore everywhere, because the canonical measure
   charges every nonempty open set. Evaluation \(S\to(A\to\mathbb C)\) is injective
   (`finitePlotSmoothEvaluation_injective`), so \(f=r(w)\).
3. **Linearity.** The function of \(r(v)+r(w)\) is left \(\Gamma\)-invariant, and by
   `Lp.coeFn_add` it represents \(v+w\) almost everywhere. Step 2 gives
   \(r(v+w)=r(v)+r(w)\). In the same way `Lp.coeFn_smul` gives
   \(r(c\,w)=c\,r(w)\). So \(r\) is a linear map \(j:W\to S\). The first clause of
   the statement is the property of \(r(w)\) chosen in step 1.
4. **Injectivity.** If \(j(v)=j(w)\), then \(v\) and \(w\) are almost everywhere
   equal to the same function \(q\mapsto\varphi(\bar q)\). By `Lp.ext` they are equal
   in \(L^2([G])\), hence in \(W\).
5. **Translation.** Let \(g\in A\) and \(v,w\in W\) with \(w=R(g)v\). The right
   translate \(x\mapsto\varphi_v(xg)\) is the function of
   `finitePlotSmoothRightAction F G g (j v)`. It is left \(\Gamma\)-invariant, by
   associativity of the product, and by `canonicalL2RightAction_ae_eq` it represents
   \(R(g)v=w\) almost everywhere. Step 2 gives
   \(j(w)=\) `finitePlotSmoothRightAction F G g (j v)`.
6. **The compact action.** Let \(k\in K_\infty\) and \(w\in W\), with open subgroup
   \(L\le A_f\) fixing \(w\). The vector \(R(\mathrm{ofInfinite}(k))w\) lies in \(V\) by
   the invariance clause of `IsIrreducibleSubrepresentation`. It is
   \(K_\infty\)-finite by `IsFiniteVector.action`. The translations by the two
   factors commute (`factors_commute`), so by `ProductSmoothVectors.finite_comm`
   the subgroup \(L\) still fixes it. It therefore lies in \(W\), and step 5 gives
   the covariance.
7. **The finite action.** Let \(b\in A_f\) and \(w\in W\). By the same commutation,
   \(R(\mathrm{ofFinite}(b))\) is an intertwining operator of the restriction of
   \(R\) to \(K_\infty\), so `IsFiniteVector.map` keeps
   \(R(\mathrm{ofFinite}(b))w\) finite under \(K_\infty\). The vectors fixed by an open
   subgroup of \(A_f\) form the subrepresentation `Langlands.smoothSubrepresentation`
   of \(R\circ\mathrm{ofFinite}\), so \(R(\mathrm{ofFinite}(b))w\) is again fixed by
   one. It lies in \(V\) by invariance, hence in \(W\), and step 5 gives the
   covariance.
8. **The enveloping action.** Let \(D\) be an element of the enveloping algebra and
   \(w\in W\). By `adelicL2FiniteVectorSmoothness`, \(w\) is a smooth vector for
   \(\sigma\), which gives \(w'\in\) `smoothVectors I σ` with the same underlying
   vector. By `adelicL2FiniteVectorEnveloping`, applied to the closed invariant
   subspace \(V\), the derivative \(x=D\cdot w'\) lies in \(V\) and is a finite vector,
   so \(x\in W\). By `canonicalL2EnvelopingAction`, applied to \(w'\) and \(j(w)\), the
   function of `actualAdelicEnvelopingAction F G hsmooth D (j w)` is left
   \(\Gamma\)-invariant and represents \(x\) almost everywhere. Step 2 gives
   \(j(x)=\) `actualAdelicEnvelopingAction F G hsmooth D (j w)`.

## Comparison with the source

The source is Getz–Hahn, *An Introduction to Automorphic Representations, with a view
toward trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`).

- (6.24), printed p. 170 (PDF p. 184), writes \(K=K_\infty K^\infty\) and defines the
  \(K\)-finite vectors \(V_{\mathrm{fin}}\) of a unitary representation. The subspace
  \(W\) is the corresponding space for the closed irreducible subspace \(V\) of
  \(L^2([G])\): finiteness under \(K_\infty\) and a fixing open subgroup of \(A_f\).
- In the proof of Theorem 6.6.4, printed p. 172 (PDF p. 186), a discrete automorphic
  representation is embedded in \(L^2([G])\), its elements are viewed as functions
  on \([G]\), and \(V_{\mathrm{fin}}\) is shown to lie in the space of automorphic
  forms. That inclusion is a map of \((\mathfrak g,K_\infty)\times
  G(\mathbb A_F^\infty)\)-modules because the actions on both sides are given by
  right translation and differentiation of the same functions. The book leaves this
  implicit. The theorem proved here makes it explicit. It names the function
  attached to a vector of \(W\) as the unique continuous \(\Gamma\)-invariant
  representative (steps 1 and 2), and it proves that this assignment is linear and
  injective and is compatible with the \(K_\infty\)-, \(A_f\)- and enveloping actions
  (steps 3–8). The analytic inputs of that proof (smoothness of the finite vectors,
  \(\mathcal Z(\mathfrak g)\)-finiteness and moderate growth) enter through the
  theorems `irreducibleSubrepresentationFiniteVectorAutomorphy` and
  `adelicL2FiniteVectorSmoothness`.
- The scalar automorphy conditions of `IsAutomorphicFunctionOn` and the smoothness
  convention for functions on \(A\) follow Borel–Jacquet, *Automorphic Forms and
  Automorphic Representations* (`borel-jacquet-1979-automorphic`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`),
  §§4.1–4.2, printed pp. 194–195 (PDF pp. 189–190).
