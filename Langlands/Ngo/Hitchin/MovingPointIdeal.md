# Moving point ideals along a smooth open curve

Let $Y$ be a separated scheme over a field $k$ and let $j:V\to Y$ be an
open immersion over $k$ with $V$ smooth of relative dimension one over $k$.
For any $k$-point $s$ of $V$, `pointInvertible` shows that the ideal of
$j(s)$ in $Y$ is invertible. If $V$ is connected, `pointClass_eq` identifies
the images of any two such ideal classes in `lineComponents Y`.

The argument derives this relation from the family definition of
`lineComponents` and the relative Cartier criterion of
`WeilConjectures.AlgebraicGeometry.RelativeEffectiveCartier`. First,
`sectionIdeal` treats a section of a separated morphism $X\to T$ that
factors through an open $V\subseteq X$ as a section of a smooth relative
curve $V\to T$. The section is a closed immersion. Its ideal restricts to
the section ideal on $V$ by base change of closed immersions (`ker_comap`).
There the subscheme maps isomorphically to $T$, so it is finite and flat
over $T$ and the criterion gives invertibility. Off the support the ideal
is the unit ideal. These two opens cover $X$.

Apply this argument to the graph in $V\times_k Y$ with the diagonal in
$V\times_k V$ as its lift. The resulting ideal defines `graphClass`.
Pasting the parameter fiber square with the square of the graph shows that
the graph pulls back to $j(s)$. The point ideal is itself invertible by
`sectionIdeal`, so the comparison for pullback of invertible ideals gives
`graphClass_fiber`. For connected $V$, `lineClass_family` now gives the
claimed equality. The classes used here are those of the ideals themselves.
