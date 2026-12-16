# Base change of sequential presentations

`Langlands.IndSchemePresentation.BaseChangeStatement` is a proposition at
universes `u` (the rings and test algebras) and `v` (the values of the
functors). This file states it and does not prove it.

It quantifies over commutative rings $k$ and $k'$ with an algebra structure
$k \to k'$, a functor $F$ from commutative $k$-algebras to `Type v` and a
presentation $P$ of $F$ (`Langlands.IndSchemePresentation F`) with stages
$X_n$ over $\operatorname{Spec} k$. The restriction of $F$ to commutative
$k'$-algebras is the composite of
`Langlands.GroupScheme.SmoothNormalizer.res`, which regards a $k'$-algebra as
a $k$-algebra through $k \to k'$, with $F$. The proposition asserts that this
restriction has a presentation $P'$ such that

- each stage $P'.X_n$ is isomorphic, over $\operatorname{Spec} k'$, to the
  base change $X_n \times_{\operatorname{Spec} k} \operatorname{Spec} k'$
  (`Over.pullback` along `Spec.map` of the structure map);
- $P'$ has projective stages whenever $P$ has;
- $P'$ has stages of finite type whenever $P$ has.

The statement records only an abstract isomorphism of stages; it does not
specify how the points maps of $P'$ are related to those of $P$.

## Mathematical content

For a $k'$-algebra $A$, maps $\operatorname{Spec} A \to X_n \times_k k'$ over
$\operatorname{Spec} k'$ correspond to maps $\operatorname{Spec} A \to X_n$ over
$\operatorname{Spec} k$, naturally in $A$. Under this correspondence the
points maps, injectivity, compatibility and exhaustion of $P$ give those of
$P'$. Closed immersions, projective morphisms (in the sense of
`AlgebraicGeometry.IsProjectiveMorphism`), quasi-compact morphisms and
morphisms locally of finite type are stable under base change.

## Source

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, p. 39, writes the affine Grassmannian over the algebraic closure
$\bar k$ as $\mathcal G \otimes_k \bar k$, and §3.3, p. 42, does the same for
the local Picard functor. This proposition says that base change of a
presentation presents the restricted functor; combined with an identification
of the restricted functor it gives these formulas at the level of
presentations.
