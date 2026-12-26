# Constructing the twisted coordinates

`twistedCoordinates` proves `TwistedCoordinatesStatement` at the universe levels of the statement. The proof uses the strict inverse function theorem in the ambient coordinate space $E=M\times T$ of the chart $e$, which satisfies `ChartAddition`. The auxiliary results are private to the module and are stated for an arbitrary nontrivially normed field.

## Tangent maps and the product rule

Say that a map $u$ from a normed space $Z$ to $G$ has tangent $A:Z\to E$ if $u(0)=1$, $u$ is continuous at $0$ and $z\mapsto e^{-1}(u(z))$ has strict derivative $A$ at $0$. This is the same calculus as in the module `SliceDifferentialProof`.

- For a continuous linear map $A$, the map $z\mapsto e(A z)$ has tangent $A$.
- If $u$ has tangent $A$ and $v$ has tangent $B$, then $z\mapsto u(z)v(z)$ has tangent $A+B$. Indeed, $e^{-1}(uv)$ is the sum of $e^{-1}(u)+e^{-1}(v)$ and of the multiplication error of `ChartAddition` composed with $(e^{-1}(u),e^{-1}(v))$, and this composition has derivative zero.

## Charts with tangent the identity

Let $u:E\to G$ have tangent the identity and let $V$ be a neighborhood of $0$. Applying the inverse function theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`) to $x\mapsto e^{-1}(u(x))$ and composing with $e$ gives an open partial homeomorphism; restricting its source to a small open set gives a chart $c$ with $c(0)=1$, $c=u$ on its source, and source inside $V$. Its inverse composed with $e$ has derivative the identity at $0$ by the local left inverse rule (`HasStrictFDerivAt.to_local_left_inverse`). The map $p\mapsto c(p_1)\,e(p_2)$ on $E\times E$ has tangent $(p_1,p_2)\mapsto p_1+p_2$ by the product rule, so
$$p\mapsto c^{-1}(c(p_1)\,e(p_2))-(p_1+p_2)$$
has strict derivative zero at $0$.

## The two charts

Write $i$ and $j$ for the inclusions of $M$ and $T$ into $M\times T$, and $X$, $Y$ for the projections.

For $r$, apply the construction to $p\mapsto e(iX p)\,e(jY p)$, whose tangent is $iX+jY=\mathrm{id}$, with $V$ the set of $p$ such that $p_2$ lies in the source of $f$ and $\iota(f(p_2))=e(0,p_2)$. Precomposing the resulting chart with the product of halving on $M$ and $f^{-1}$ gives $r$, defined at $(0,1)$, with $r(x,h)=e(x/2,0)\,\iota(h)=g(x)\iota(h)$ on its source.

For $q$, apply the construction to
$$p\mapsto e(\tfrac12 p_1,0)\;e(0,p_2)\;e(\tfrac12 p_1,0),$$
whose tangent is $\tfrac12 iX+jY+\tfrac12 iX=\mathrm{id}$, with $V$ intersected with the set where $\theta(g(p_1))^{-1}=g(p_1)$. On the source of $q$, the two assumed identities rewrite the middle factor as $\iota(f(p_2))$ and the last factor as $\theta(g(p_1))^{-1}$, which gives the stated formula for $q$; the zero-derivative estimate is the one of the construction.

Finally, for $x$ with $(x,0)$ in the source of $q$, the formula and $f(0)=1$ give $q(x,0)=g(x)\theta(g(x))^{-1}$. Since $q$ is injective on its source, $x\mapsto g(x)\theta(g(x))^{-1}$ is injective on the neighborhood of zero consisting of these $x$.
