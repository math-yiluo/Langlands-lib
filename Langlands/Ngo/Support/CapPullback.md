# Pullback of degree minus one cap operators

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.6.1, pp. 125–126, uses the relative cap product after passage to a strict local base and evaluates the resulting operators at geometric points. `CapPullbackStatement` isolates the compatibility of the operator construction with these changes of base.

Let $g\colon Y\to X$ be a morphism of schemes with Noetherian underlying spaces and let $F$ denote derived pullback on bounded constructible complexes with the specified coefficients. `capPullMonoidal` restricts the strong monoidal structure of derived pullback to these categories. Write $s_n\colon F(K[n])\simeq (FK)[n]$ for its shift isomorphisms.

Given $c\colon H\otimes A\to A$, `pullCapAction` composes the tensor comparison $FH\otimes FA\to F(H\otimes A)$ with $F(c)$. For $a\colon\mathbf 1[1]\to H$, `pullCapClass` forms the composite
$$
\mathbf 1[1]\longrightarrow(F\mathbf 1)[1]\xrightarrow{s_1^{-1}} F(\mathbf 1[1])\xrightarrow{F(a)} FH,
$$
using the shifted unit comparison for the first arrow. Write $D(c,a)\colon A\to A[-1]$ for `capGenerator`. Then
$$
s_{-1}\circ F(D(c,a))=D(\operatorname{pullCapAction}(c),\operatorname{pullCapClass}(a)).
$$

If $b\colon A\to B$ intertwines $c$ with an action $d$ of $H$ on $B$, then $F(b)$ intertwines their pulled-back actions. For **every** $v\colon\mathbf 1[1]\to FH$ on $Y$, the resulting operators on $FA$ and $FB$ commute with $F(b)$, using $F(b)[-1]$ on the targets. This includes classes that only arise on a local base. Identifying the pulled-back action with a geometric fibre cap product requires a separate comparison.
