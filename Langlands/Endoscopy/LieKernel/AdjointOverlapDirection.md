# A compact family of regular directions

Let $G$ be a connected reductive group over a nonarchimedean local field $F$
of characteristic zero. Write $V$ for its rational Lie algebra and $gz$ for
$\operatorname{Ad}(g)z$. Put
$$
  f(z)=[t^i]\det(t-\operatorname{ad} z),\qquad
  i=\min_{z\in V}\operatorname{ord}_{t=0}\det(t-\operatorname{ad} z).
$$
This is `AdjointOverlap.coeff`. The definition uses
`RegularGeneric.adMinTrailingDegree`. The characteristic polynomial is
invariant under conjugation, hence so is $f$.

`exists_directions` constructs a compact $D\subset\{f\ne0\}$ such that for
every $g\in G(F)$ some $v\in D$ satisfies $gv\in D$. This is a consequence
of the Cartan cover and the open adjoint slice, used to find line segments
inside overlaps of compact sets.

## Finding a fixed vector

Extend a maximal split torus $S$ to a maximal torus $T$. The theorem
`RegularGeneric.exists_maxGenEigenspace_eq_range` supplies $y$ for which
the generalized zero eigenspace of $\operatorname{ad}y$ is $\mathfrak t$.
This space contains $y$. By the Fitting decomposition its sum with
$\operatorname{im}(\operatorname{ad}y)$ is $V$. The adjoint slice theorem
`adjointSlice_nhds_one` now gives a neighborhood of $y$ inside the union of
the conjugates of $\mathfrak t$. Nonvanishing of $f$ holds almost everywhere
by `RegularGeneric.ae_coeff_adMinTrailingDegree_ne_zero`. Since additive
Haar measure is positive on nonempty open sets, the neighborhood contains
$gx$ with $x\in\mathfrak t$ and $f(gx)\ne0$. Invariance gives $f(x)\ne0$.
The action of $S(F)$ fixes $x$ by functoriality of the adjoint action and
commutativity of $T$. This proves `exists_fixed`.

## Using the cover

Apply `rationalSplitCentralUniformizerCover_of_jointSpecialCompactBasis`
with `jointSpecialCompactBasisExistence`. It provides compact $H,Y$ such
that every $g$ has a factorization $g=zksl$, where $k\in H$, $l\in Y$,
$s\in S(F)$ is a uniformizer power and $z$ is in the split central component.
Here $z$ comes from equality in the left quotient. Its adjoint action is
trivial by `IsCentral.adjoint_eq`. Thus $g(l^{-1}x)=kx$. The union of the
images of $Y$ under $l\mapsto l^{-1}x$ and of $H$ under $k\mapsto kx$ is the
required compact set, since the adjoint action is continuous and $f$ has
the constant nonzero value $f(x)$ there.
