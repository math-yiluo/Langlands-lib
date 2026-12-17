# Equivariant induction with twisted point sets

Fix a finite field $k$, a smooth commutative group scheme $G$ over $k$,
and a property $P$ of finite type $k$-schemes equipped with a $G$-action.
Write $\sigma$ for geometric Frobenius on the points over $\bar k$.
For $p\in G(\bar k)$ and $n\in\mathbb N$, `DegreeFixedTwist` denotes

$$D_X(p,n)=\{x\in X(\bar k)\mid p\cdot \sigma^n(x)=x\}.$$

`EquivariantInductionStatement` in `Langlands.Ngo.Counting` gives two
sufficient conditions for $P$ to hold on every such scheme.

1. It holds on separated schemes.
2. It passes from $U$ and $Z$ to $X$ for an equivariant open immersion
   $j:U\to X$ with $U$ separated and an equivariant closed immersion
   $i:Z\to X$ with $Z$ reduced and image the complement of $j(U)$.
   In this step one may use equivariance on all test schemes and the
   following equivalence for every $p,n$,

   $$D_U(p,n)\sqcup D_Z(p,n)\simeq D_X(p,n),$$

   acting on the two summands by composition with $j$ and $i$.

There is no finiteness assertion about these sets at $n=0$.

This auxiliary principle comes from Noetherian induction for the
finite type scheme case of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §8.1.6, p. 138. One can induct on the closed images of schemes
immersed as closed subschemes of the original scheme, allowing arbitrary
actions on the sources. For a nonempty source, use the dense separated
open given by `stableSeparatedOpen` and its reduced closed complement.
The complement has strictly smaller closed image. Invariance of the
open and the action on the complement are the two conclusions of
`Langlands.GroupScheme.SchemeAction.SeparatedCutStatement`.

The point decomposition is natural because every geometric point
factors uniquely through the immersion of the piece containing its
image. The source of a geometric point is reduced. Both inclusions are
defined over $k$ and equivariant, hence commute with $p\cdot\sigma^n$.
Monicity then reflects the fixed point equation.
