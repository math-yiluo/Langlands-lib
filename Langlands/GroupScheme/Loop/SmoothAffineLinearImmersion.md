# The affine Grassmannian of a smooth affine group in a general linear one

`Langlands.GroupScheme.Loop.SmoothAffineLinearImmersionStatement` is a
proposition at universe `u`. This file states it and does not prove it.

It quantifies over a field $K$ and a group scheme $J$ over
$\operatorname{Spec} K[[t]]$ whose structure morphism is smooth and affine
(`Smooth J.X.hom`, `IsAffineHom J.X.hom`). It asserts that for some natural
number $r$ there is a natural transformation

$$\alpha : \texttt{grassmannian}\ J \longrightarrow
  \texttt{grassmannian}\,\mathrm{GL}_r$$

of functors on commutative $K$-algebras, where $\mathrm{GL}_r$ is
`GeneralLinear.groupScheme (Fin r)` over $K[[t]]$, that is an immersion on
affine tests (`Langlands.IsImmersionOnAffines`): every $\alpha_A$ is
injective, and for every point $x$ of the target over $A$ there are an ideal
$I$ of $A$ and a set $s \subseteq A$ such that, for every $K$-algebra map
$f : A \to B$, the image of $x$ over $B$ lies in the image of $\alpha_B$
exactly when $f$ kills $I$ and the images of $s$ generate the unit ideal of
$B$. In other words, the pullback of the source along $x$ is represented by
the locally closed subscheme $V(I) \cap \bigcup_{a \in s} D(a)$ of
$\operatorname{Spec} A$.

The proposition only asserts that some such $r$ and $\alpha$ exist. This is
what is needed to restrict a finite type presentation of the general linear
affine Grassmannian to the one of $J$, with
`Langlands.IndSchemePresentation.ImmersionSubfunctorStatement`.

## Mathematical origin

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.3, pp. 41–42, uses that the affine Grassmannian of the smooth
commutative group scheme $J_a$ over $\mathcal O_v$ is an ind-scheme. The
proposition is the first step of the proof of Pappas and Rapoport, *Twisted
loop groups and their affine flag varieties*, Adv. Math. 219 (2008),
Theorem 1.4, pp. 125–126: the affine Grassmannian of a smooth affine group
scheme over $k[[t]]$ is a locally closed sub-ind-scheme of a general linear
one, hence of ind-finite type.

The expected $\alpha$ is a change of structure group
(`Langlands.GroupScheme.Loop.mapGroupOfTwists`). By Pappas and Rapoport,
Proposition 1.3(b), p. 125, $J$ embeds as a closed subgroup of
$\mathrm{GL}_n \times \mathbb G_m$ with quasi-affine quotient, so the change
of group into $\mathrm{GL}_n \times \mathbb G_m$ is an immersion of affine
Grassmannians; the block diagonal embedding of the reductive group
$\mathrm{GL}_n \times \mathbb G_m$ into $\mathrm{GL}_{n+1}$ has affine
quotient, so the further change of group is a closed immersion (compare
`Langlands.GroupScheme.Loop.ReductiveLinearClosedEmbeddingStatement`).

The affine Grassmannian of `grassmannian` classifies torsors on the disc with
a section over the punctured disc on all commutative $K$-algebras; Pappas and
Rapoport define it as the fpqc quotient of loop groups. The two agree for
smooth groups, but the proposition is about the torsor functor.
