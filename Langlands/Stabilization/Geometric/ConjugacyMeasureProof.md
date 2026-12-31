# Comparison of invariant measures on one conjugacy class

The theorem `conjugacyMeasure` proves `ConjugacyMeasureStatement`. Let $G$ be a
second countable locally compact Hausdorff group with its Borel sets. We
compare $\sigma$-finite measures invariant under $y\mapsto g^{-1}yg$ for
every $g\in G$. A measure carried by a class assigns full measure to that
class, which may have a boundary in $G$.

## Constant density on the class

Suppose $\mu\leq\nu$ are invariant and $\nu$ is nonzero and carried by the
class of $x$. Let $f=d\mu/d\nu$. For each $g$, `MeasurableEmbedding.rnDeriv_map`
applied to conjugation gives $f(g^{-1}yg)=f(y)$ for $\nu$-almost all $y$.
The exceptional set of $y$ can depend on $g$. The two sides are jointly
measurable, so Fubini against left Haar measure gives a conull set of $y$
for which this equality holds for Haar-almost all $g$.

Choose such a $y$ in the class with $f(y)<\infty$. For any other good
point $z=kyk^{-1}$ in the class, apply the equality for $z$ at $g$ and
the one for $y$ at $k^{-1}g$. Left invariance gives a common $g$, and
$$g^{-1}zg=(k^{-1}g)^{-1}y(k^{-1}g).$$
Thus $f(z)=f(y)$. Recovering $\mu$ from its density
gives $\mu=f(y)\nu$.

To compare two nonzero measures carried by the class, compare each with
their sum. Both scalars are nonzero, so their ratio gives the desired
finite scalar. The zero measure is handled separately.

## Realization on the quotient

The centralizer is closed. Its left quotient is locally compact, second
countable and Hausdorff. The conjugacy map descends continuously to it,
and equality of conjugates is precisely equality of cosets. On each member
of a countable compact cover this continuous injection is a closed embedding.
Images of Borel sets are thus countable unions of Borel sets. In particular
the class, which is the range, is Borel.

The pushforward of the given regular quotient measure is $\sigma$-finite
by the measurable embedding. Equivariance for right translation gives
conjugation invariance. The restriction of the original measure to the
class is invariant because conjugation preserves the class. Applying the
comparison above to these two measures gives
$$\mu|_{C_x}=c\,p_*m,\qquad p(G_xg)=g^{-1}xg.$$
The pushforward is nonzero since $m$ is nonzero. Consequently $c\ne 0$
exactly when the restriction is nonzero, equivalently when $\mu(C_x)\ne 0$.
