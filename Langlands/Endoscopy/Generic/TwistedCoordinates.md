# First-order coordinates for twisted Fourier tests

`TwistedCoordinatesStatement` gives two local coordinate systems for twisted descent near the identity. Let $F$ be a nontrivially normed field of characteristic zero, $M,T$ complete normed spaces over $F$, $G$ a topological group and $H$ a group with a topology. Take an automorphism $\theta$ of $G$ and a homomorphism $\iota:H\to G$. Let $e$ be an open partial homeomorphism from $M\times T$ to $G$ satisfying `ChartAddition` over $F$. Let $f$ be an open partial homeomorphism from $T$ to $H$ taking zero to one. Assume that near zero
$$\iota(f(t))=e(0,t),\qquad \theta(e(x,0))^{-1}=e(x,0).$$

Put $g(x)=e(x/2,0)$. The maps
$$r(x,h)=g(x)\iota(h),\qquad q(x,t)=g(x)\iota(f(t))\theta(g(x))^{-1}$$
give open partial homeomorphisms to $G$ near $(0,1)$ and $(0,0)$, respectively. The source of $q$ projects into the source of $f$, $q(0)=1$, and $x\mapsto g(x)\theta(g(x))^{-1}$ is injective on a neighborhood of zero. The error
$$q^{-1}(q(v)e(w))-(v+w)$$
has strict derivative zero at $(0,0)$.

This gives the product chart and injectivity used in `TwistedBoxStatement`, together with a differential estimate for multiplying on the right by an element in the ambient chart. It follows from strict differentiation of products in $e$ and the inverse function theorem. The two contributions of $x/2$ give the identity derivative in the moving coordinates of $q$.
