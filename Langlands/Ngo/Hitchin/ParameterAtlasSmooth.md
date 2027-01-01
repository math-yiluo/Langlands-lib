# Lifting torsors and smoothness of parameter charts

In Proposition 4.3.5 of *Le lemme fondamental pour les algèbres de Lie*
(p. 59), Ngô proves smoothness of the Picard stack over the Hitchin base
by vanishing of the obstruction on a curve. At the start of §5.5 (p. 98)
he uses smoothness to study the sheaf of components. The following derived
criterion separates the deformation argument from the existence of a chart.

Let $X$ be smooth of relative dimension one and proper over a field $k$.
Take a $k$-scheme $A$, a scheme $C$ over $X$ and a parameter
$a : A \times_k X \to C$ over $X$. Suppose the smooth commutative group
scheme $J$ over $C$ embeds as an open subgroup of a commutative group
scheme $M$ affine over $C$. This includes the identity embedding when
$J$ is affine over $C$.

Write $F$ for the presheaf of isomorphism classes of the parameter stack.
On a test $T \to A$ its objects before passage to classes are fppf torsors
on $T \times_k X$ under the pullback of $J$ by the parameter.
`ParameterAtlasSmoothStatement` asserts both of the following.

* For every $\operatorname{Spec} R \to A$ and ideal $I$ with $I^2=0$,
  restriction from $R$ to $R/I$ is surjective on $F$. This assertion
  requires no atlas.
* For every `FamilyAtlas` of $F$ whose chart is locally of finite
  presentation over $A$, the chart is smooth over $A$. The atlas includes
  smooth surjective overlap covers over tests, with lifts of matching pairs.

The second assertion gives the smoothness hypothesis of
`PicardAtlasComponentsStatement`. The existence of an atlas and the
geometric affineness condition in that comparison are separate inputs.
