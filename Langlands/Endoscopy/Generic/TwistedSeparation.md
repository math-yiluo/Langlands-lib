# Separation of fixed points for an involution

`TwistedSeparationStatement` gives the involution case of the separation
argument in Varma, *On descent and the generic packet conjecture*, Condition
3.4 and Lemma 3.5, pp. 119–120. It uses an explicit spectral bound in a
faithful representation and describes the full fiber in the convention of
`TwistedSubmersionStatement`.

Let $\theta$ be an involutive automorphism of $G$, and identify $H$ via
$\iota$ with the full fixed subgroup. Let $\rho:G\to\mathrm{GL}_n(F)$ be
injective. Assume that for each $m\in V\subset H$, every root $z$ of the
characteristic polynomial of $\rho(\iota(m))$ in an algebraically closed
ultrametric normed extension $K$ of $F$ satisfies

$$\lVert z-1\rVert < \lVert 2\rVert.$$

For $m,l\in V$, equality $g\iota(l)\theta(g)^{-1}=\iota(m)$ is then
equivalent to $g=\iota(j)$ with $j^{-1}mj=l$. Consequently the nonempty
fibers in $G\times V$ of $(g,m)\mapsto g\iota(m)\theta(g)^{-1}$ are
transitive under $(g,m)\mapsto(g\iota(j),j^{-1}mj)$ in the sense that any
two points on a fiber are so related. This applies to nonsemisimple points
as well. The statement requires neither a topology on the groups nor
conjugation invariance of $V$. Invariance of $V$ is needed separately for
the right action to preserve the entire domain.
