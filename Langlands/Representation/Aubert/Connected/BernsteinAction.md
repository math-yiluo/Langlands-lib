# BernsteinAction

## Gluing regular Ext on finite length

In `Langlands.Aubert.General.RationalPointFamily`, `rationalBernsteinSum hG T`
forms the finite biproduct of `rationalRegularExt hG n` for $0\le n\le
\operatorname{rank} T$ in smooth representations. A morphism acts by the
induced contravariant morphism in every degree. For a maximal split torus,
`rationalBernsteinAction` restricts this functor to finite length on both
sides, using `RationalRegularExtFiniteLength hG` as a hypothesis. Closure
under binary biproducts yields closure under finite products. The canonical
isomorphism from the biproduct to the product then gives finite length.

`rationalBernsteinRankIso` identifies this functor on the rank-$t$ category,
after inclusion into smooth representations, with regular Ext in degree
$d=\operatorname{rank} T-t$. It assumes `RationalBernsteinConcentrationStatement`
in addition to degreewise finiteness. The projection onto the $d$ summand
has inverse the corresponding injection. To check the composite on the sum,
project onto each summand. In degree $d$ the biproduct identities apply,
and in every other degree the target is zero by concentration. Naturality
is the component formula for `biproduct.map`.

The construction implements the support-size prescription of Cheng and
Kaletha (`cheng-kaletha-2607-10660-v1`), Theorem 2.5.1 and Definition 2.5.2,
p. 12, based on Bernstein, *Representations of p-adic Groups*, notes by
Rumelhart, §5.1, Theorem 31, p. 100 (`bernstein-rumelhart-1992-representations`).
The finite sum and its projections give explicit maps even on objects with
more than one support size. No proof of either cohomological hypothesis is
included here.
