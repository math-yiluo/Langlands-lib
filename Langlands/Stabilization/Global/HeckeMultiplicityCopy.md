# The canonical action on a chosen copy in an ordinary Hecke fibre

This module restricts the canonical right action of the full adelic group
$G(\mathbb A_F)$ on $L^2$ of the canonical quotient (`HeckeDiscrete.regular`)
to the chosen irreducible copy `D.copyOf a` of an isotypic part $a$. It turns
the restriction into a `TestAction` on a symmetric Hecke space and shows that
this action realizes the copy in the sense of `HeckeDiscrete.Realizes`
(module `HeckeMultiplicity`). It supplies the third clause of
`HeckeMultiplicityStatement`, the realization of the selected copies used in
Arthur, *The Endoscopic Classification of Representations*, §3.4, pp. 151–152,
and Mok, *Endoscopic classification of representations of quasi-split unitary
groups*, arXiv:1206.0882v5, §4.3, pp. 97–98.

## Joint continuity

`isContinuousRepresentation_of_norm_eq` is a general lemma. Let $\pi$ be a
homomorphism from a topological group into the bounded operators on a normed
space. Suppose every $\pi(g)$ preserves norms and every orbit map
$g\mapsto\pi(g)x$ is continuous. Then $(g,x)\mapsto\pi(g)x$ is jointly
continuous (`IsContinuousRepresentation`). The proof is the usual estimate
$$\|\pi(g)x-\pi(g_0)x_0\|\le\|x-x_0\|+\|\pi(g)x_0-\pi(g_0)x_0\|,$$
in which norm preservation removes the operator $\pi(g)$ from the first term,
followed by squeezing to zero along the neighbourhood filter of $(g_0,x_0)$.

## The restricted action

* `HeckeDiscrete.copyAction a` is `IsotypicTrace.restrictAction` of the
  bounded canonical action to `(D.copyOf a).space`. It is defined using the
  invariance of the copy. Its values are the canonical action on the
  underlying vectors (`copyAction_apply`, by `rfl`).
* `norm_copyAction` and `continuous_copyAction` say that it preserves
  norms and has continuous orbits. Both are inherited from the canonical
  action, and the subspace topology gives the orbit continuity.
* `integrable_copyAction` gives integrability of $g\mapsto f(g)\,\pi(g)x$ for
  a Hecke test $f$ and a vector $x$ of the copy. It applies
  `isometricActionIntegrand_integrable` to the integrable test `D.test f`.

## Compression and integration

`copyOp_apply` shows that the compression `D.copyOp a f` of
`canonicalIntegratedAction` to the copy acts on a vector $x$ of the copy as
the Bochner integral $\int f(g)\,\pi(g)x\,dg$ of the restricted action, taken
against the same Haar measure. The canonical integrated operator applied to
$x$ is $\int f(g)\,\rho(g)x\,dg$ by definition
(`L2Factorization.canonicalIntegratedAction_apply`). The inclusion of the
closed copy is a continuous linear map, so it commutes with the integral
(`ContinuousLinearMap.integral_comp_comm`). The integral therefore lies in the
copy, and the orthogonal projection onto the copy fixes it
(`Submodule.orthogonalProjectionOnto_mem_subspace_eq_self`).

## The test action and the realization

`HeckeDiscrete.copyTestAction a σ ht` is the `TestAction` on the symmetric
Hecke space `X.D.symmetric σ` with Haar data `HeckeDiscrete.volume X`. Its
space is the copy, its action is `copyAction`, and the operator of a test $f$
is `D.copyOp a f`. Joint continuity comes from the lemma above, the
integral formula from `copyOp_apply`, and trace class from the hypothesis
`ht : ∀ f, IsTraceClass (D.copyOp a f)`.

`realizes_copyTestAction` proves `D.Realizes a σ (D.copyTestAction a σ ht)`:

* Topological irreducibility of the restricted action is
  `L2Factorization.restrictAction_isTopologicallyIrreducible`. It applies to
  the invariant subspace `(D.copyOf a).space`, which is minimal among closed
  invariant subspaces, with its unit vector `(D.copyOf a).point`.
* The intertwining equivalence is the identity of the copy. The intertwining
  identity holds by `rfl`.
* The trace of each operator of the test action is, by definition, the
  single-copy character `D.character a`.
