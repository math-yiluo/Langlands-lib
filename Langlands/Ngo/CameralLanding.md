# The root conditions from connected components

The proof of Proposition 2.4.7 in B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), pp. 36–37, uses the surjection on geometric components from the centre to the regular centralizer. This module derives the inclusion of the image of the normalized comparison in the root subgroup from `KostantCentralizerComponentsStatement`, the corresponding input for the Kostant section. The component statement is an explicit hypothesis here.

Let $G$ have a split pinning over a field $k$ satisfying `GoodCharacteristic`. Take an action representing the adjoint action, a characteristic map and a Kostant section as in `IsCharacteristicMap` and `IsKostantSection`. For every comparison $j$ satisfying `IsComparison`, `IsComparison.mem_rootPoints_of_components` proves

$$
  j_D(a)\in J'(D)\qquad (a\in J(D))
$$

on every affine test $D$ over the toral invariants. The tests can be nonreduced. `IsComparison.toRootFunctor` is the natural homomorphism $J\to J'$ obtained by restricting the codomain via `Cameral.factor`. The lemma `IsComparison.toRootFunctor_inclusion` recovers $j$ after composition with the inclusion. Bijectivity is a separate question.

## Proof

Fix a geometric point $e$ of the cameral cover of $D$ with values in an algebraically closed field $K$, and a root $i$ whose reflection fixes $e$. The toral projection $x$ of $e$ annihilates the linear form of this root by `ReflectionFixed.vanish`. Its restriction to the invariants gives the geometric fibre $X=J_K$. The inclusion of the regular centralizer in the pullback of $G$ is closed, so $X$ is affine.

On each affine point $q\colon\operatorname{Spec} A\to X$, `fibreRoot` evaluates the root of the comparison at the toral lift obtained from $x$ via $K\to A$. This value is natural in $A$ by `comparison_evaluation`. For a field $A$ it squares to one by `reflectionFixed_of_vanish` and `rootValue_sq`. The chosen root and `GoodCharacteristic` imply that $2$ is nonzero in each such field. In the absence of roots no sign argument is needed.

The lemma `sign_on_components` evaluates a natural function of this kind at the universal affine point of $X$ to obtain a regular function $h$. Its loci $V(h-1)$ and $V(h+1)$ are complementary, as is seen by testing at the residue field of each point. Thus both loci are open and closed. If a morphism $Y\to X$ induces a surjection on connected components, and the function is one at all field points through $Y$, then the first locus contains every connected component of $X$.

Use a scheme-theoretic centre and its base change for $Y$. The component statement supplies the map, its compatibility with the inclusion into the pullback of $G$, and the required surjection. The projection of any field point through this map is central. By `IsComparison.center_root` every root has value one on it, even before evaluation. Finally `fibreRoot_at_point` transports the original section $a$ along the map $D\to K$ induced by $e$ and identifies the resulting value with `rootValue e i (j.app D a)`. This proves precisely the geometric test in `rootPoints`.
