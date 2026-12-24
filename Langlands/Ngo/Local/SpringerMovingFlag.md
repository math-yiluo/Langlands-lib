# Moving classical flags and the affine Springer fibre

In the proof of Proposition 3.7.1, Ngô uses the fact that the fibre of the
fixed affine flag locus over a nonregular point of the affine Springer
fibre has dimension at least one. See *Le lemme fondamental pour les
algèbres de Lie*, §3.7, pp. 46–47. This module isolates the classical
Springer fibre assertion that suffices for the field formulation in
[SpringerFlagDimension](SpringerFlagDimension.md).

Let $k$ be finite, $K$ an algebraic closure of $k$, and $G$ a split
pinned group over $k$ in the specified good characteristic. Use the
adjoint action on its Lie algebra. For an algebraically closed extension
$R/K$ and a nonregular Lie algebra point $X$ over $R$,
`ClassicalMovingFlagStatement` asks for an algebraically closed extension
$i\colon R\to\Omega$ over $K$ and a point $z\in G(\Omega)$ satisfying

* $\operatorname{Ad}(z^{-1})X_\Omega\in\operatorname{Lie}(B)(\Omega)$,
  where $B$ is the positive Borel of the pinning,
* $i(t)^{-1}z\notin B(\Omega)$ for every $t\in G(R)$.

These two conditions define `MovingBorel`. The tests `residueTest` and
`residueMap` use the ground field structure through $K$. Nonregularity
means that the image of the field point is outside `lieRegular`.
A generic point on a positive-dimensional component of the classical
Springer fibre motivates the second condition.

`SpringerMovingFlagStatement` says that this assertion implies
`NonregularMovingFlagStatement`. Here the original affine Springer point
can have arbitrary field of definition over $K$. The sought fixed affine
flag must have no loop representative over any intermediate field
algebraic over that field of definition. The implication is a derived
form of the passage from a classical flag to an Iwahori reduction of a
lattice. It leaves the classical assertion as a hypothesis.
