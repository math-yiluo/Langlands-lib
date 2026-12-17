# The affine Grassmannian of a reductive group in a general linear one

`Langlands.GroupScheme.Loop.ReductiveLinearClosedEmbeddingStatement` is a
proposition at universe `u`. This file states it and does not prove it.

It quantifies over a field $K$ and a group scheme $G$ over
$\operatorname{Spec} K[[t]]$ that is reductive in the sense of
`Langlands.GroupScheme.IsReductive` (smooth and affine with connected
reductive geometric fibres). It asserts that for some natural number $r$
there is a natural transformation

$$\alpha : \texttt{grassmannian}\ G \longrightarrow
  \texttt{grassmannian}\,\mathrm{GL}_r$$

of functors on commutative $K$-algebras, where $\mathrm{GL}_r$ is
`GeneralLinear.groupScheme (Fin r)` over $K[[t]]$, that is a closed immersion
on affine tests (`Langlands.IsClosedImmersionOnAffines`): every $\alpha_A$ is
injective, and for every point $x$ of the target over $A$ there is an ideal
$I$ of $A$ such that, for every $K$-algebra map $f : A \to B$, the image of
$x$ over $B$ lies in the image of $\alpha_B$ exactly when $f$ kills $I$.

The proposition only asserts that some such $r$ and $\alpha$ exist. This is
what is needed to restrict a presentation of the general linear affine
Grassmannian to the one of $G$, with
`Langlands.IndSchemePresentation.ClosedSubfunctorStatement`.

## Mathematical origin

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, p. 39, asserts that the affine Grassmannian of a reductive
group over $\mathcal O_v$ is ind-projective, citing the literature. The
standard proof, given for smooth affine groups over $k[[t]]$ in Pappas and
Rapoport, *Twisted loop groups and their affine flag varieties*, Adv. Math.
219 (2008), proof of Theorem 1.4, pp. 125–126, embeds the group into a
general linear group and observes that the affine Grassmannian of the
subgroup is a closed sub-ind-scheme of the general linear one when the
quotient of the general linear group by the subgroup is affine. The
proposition records the conclusion of that argument for a reductive $G$.

The expected $\alpha$ is the change of structure group
`Langlands.GroupScheme.Loop.mapGroupOfTwists` along a closed embedding
$G \hookrightarrow \mathrm{GL}_r$ of group schemes over $K[[t]]$ with affine
quotient $\mathrm{GL}_r / G$. Pappas and Rapoport, Proposition 1.3(a), p. 125,
show that a flat affine group scheme of finite type over $k[[t]]$ is a closed
subgroup of some $\mathrm{GL}_n$ (in the Library:
`Langlands.GroupScheme.IntegralLinearEmbedding.exists_closedEmbedding`), and
the quotient by a reductive closed subgroup is affine by Alper, *Adequate
moduli spaces and geometrically reductive group schemes*, Algebraic Geometry
1 (2014), Theorem 9.4.1, p. 525, together with §9.7 (reductive group schemes
are geometrically reductive).

The affine Grassmannian of `grassmannian` classifies torsors on the disc with
a section over the punctured disc on all commutative $K$-algebras; Pappas and
Rapoport define it as the fpqc quotient of loop groups. The two agree for
smooth groups, but the proposition is about the torsor functor.
