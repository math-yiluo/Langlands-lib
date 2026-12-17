# Local finiteness of kernel sums modulo the split centre: proof

`Langlands.Endoscopy.Truncation.kernelFiniteness` proves
[`KernelFinitenessStatement`](KernelFiniteness.md) with no added hypothesis. The auxiliary
declarations are in the namespace `Langlands.Endoscopy.Truncation.KernelFinitenessProof`.

Write $A=G(\mathbb A_F)$, $\Gamma$ for its rational image, $A^1$ for the norm-one subgroup
`normOneSubgroup F G` and $Z=A_G$ for the canonical positive split centre
`RestrictionSplitCentre.canonicalSubgroup F G`. Let $f$ satisfy `KernelTest χ f`, and fix a
compact $K\subset A$ such that $f(g)\neq0$ implies $g\in ZK$. The kernel is
$K_f(x,y)=\sum_{\delta\in\Gamma}f(x^{-1}\delta y)$, and `column f y x` is $K_f(x,y)$.

## The projection along the split centre

`normOneEndo hG : A →* A` is `RestrictionSplitCentre.canonicalNormOneProjection` followed by
the inclusion $A^1\subset A$. Call it $P$.

- $P$ is continuous (`continuous_normOneEndo`). It is the second coordinate of the inverse of
  the topological group isomorphism
  `RestrictionSplitCentre.intrinsicNormOneDecomposition`, from the product of the positive
  points of the split centre and $A^1$ onto $A$.
- $P(z)=1$ for $z\in Z$ (`normOneEndo_centre`). By `positiveCentreEquiv`, $z$ is the image of
  a pair $(a,1)$ under the decomposition.
- $P(\delta)=\delta$ for $\delta\in\Gamma$ (`normOneEndo_rational`). Rational points have
  norm one by the product formula (`rationalSubgroup_le_normOneSubgroup`), and $P$ fixes
  $A^1$ (`canonicalNormOneProjection_coe`).

## Uniform finiteness

`finite_support` shows the following. For compact $C,D\subset A$ and any continuous map
$\theta:A\to A$, only finitely many $\delta\in\Gamma$ satisfy
$f(x^{-1}\delta\,\theta(y))\neq0$ for some $x\in C$ and $y\in D$. In that case
$x^{-1}\delta\,\theta(y)=zc$ with $z\in Z$ and $c\in K$. Applying $P$ gives
$$
\delta=P(x)\,P(c)\,P(\theta(y))^{-1}.
$$
So $\delta$ lies in the image of the compact set $C\times K\times D$ under the continuous map
$(x,c,y)\mapsto P(x)P(c)P(\theta(y))^{-1}$. The subgroup $\Gamma$ is discrete
(`AdelicGroupPoints.rationalSubgroup_discreteTopology`), so it meets every compact set in a
finite set (`Subgroup.tendsto_coe_cofinite_of_isDiscrete`). Taking $\theta$ to be the identity
gives `FiniteKernel (ContinuousMulEquiv.refl _) f`.

## Continuity, measurability and boundedness

`continuous_uncurry_column` repeats the argument of
`TraceFormula.continuous_uncurry_twistedKernel`, which assumes compact support, with
`finite_support` in place of `TraceFormula.finite_twistedKernel_support`. Each term
$(y,x)\mapsto f(x^{-1}\delta y)$ is continuous. Since $A$ is locally compact, a point has a
neighbourhood $B\times C$ with $B,C$ compact, and only finitely many terms are nonzero on it.
So the sum is a locally finite `finsum` and `continuous_finsum` applies.

Each column $x\mapsto K_f(x,y)$ is then continuous (`Continuous.uncurry_left`). Hence it is
Borel measurable and bounded on compact sets
(`IsCompact.exists_bound_of_continuousOn`). Its left invariance under $\Gamma$ is
`twistedKernel_left_mul_left` (`column_isLocallyBoundedInvariant`).

## Central characters

The subgroup $Z$ is central in $A$ (`RestrictionSplitCentre.canonicalSubgroup_le_center`,
which uses `IsAffineHom G.X.hom`). For $z\in Z$, centrality gives the following identities
(`column_mul_central_left`, `column_mul_central_right`):
$$
K_f(zx,y)=\sum_{\delta}f(z^{-1}\cdot x^{-1}\delta y),\qquad
K_f(x,zy)=\sum_{\delta}f(z\cdot x^{-1}\delta y).
$$
The character condition gives $f(z^{-1}w)=\chi(z^{-1})^{-1}f(w)=\chi(z)f(w)$ and
$f(zw)=\chi(z)^{-1}f(w)$. The constant comes out of the sum by `tsum_mul_left`, which needs no
summability. So $K_f(zx,y)=\chi(z)K_f(x,y)$ and $K_f(x,zy)=\chi^{-1}(z)K_f(x,y)$.

Together with left invariance under $\Gamma$ in each variable, this makes each column a section
with character $\chi$ (`column_isSection`) and each row a section with character $\chi^{-1}$
(`row_isSection`). For the rows, invariance is `twistedKernel_left_mul_right` with the
identity twist.

## The twisted sum

Let $b$ be a continuous automorphism of $A$ with continuous inverse such that
$b(x)\in\Gamma\iff x\in\Gamma$. Then $\delta\mapsto b(\delta)$ is a permutation of $\Gamma$.
Moreover
$$
(f\circ b)(x^{-1}\delta\,b^{-1}(y))=f\bigl(b(x)^{-1}\,b(\delta)\,y\bigr).
$$
Reindexing the sum along this permutation (`Equiv.tsum_eq`) gives
`twistedKernel Γ b.symm (f ∘ b) x y = column f y (b x)` (`twistedKernel_comp`).

For finiteness (`finite_support_comp`), take compact sets $C$ and $D$. If $\delta$ contributes
to the twisted sum for some $x\in C$ and $y\in D$, then $b(\delta)$ contributes to the ordinary
sum for $b(x)\in b(C)$ and $y\in D$. The set $b(C)$ is compact, so `finite_support` bounds the
set of such $b(\delta)$. Since $\delta\mapsto b(\delta)$ is injective, the twisted set is
finite.

## Use of the hypotheses

Every hypothesis of the statement is used. Connected reductivity supplies the projection $P$,
`IsAffineHom G.X.hom` supplies the centrality of $Z$, continuity of $f$ gives continuity of the
kernel, the character condition gives the central characters, and the support condition gives
finiteness.
