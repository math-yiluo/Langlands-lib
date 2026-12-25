# Tangency and norm comparison for the realized chart

`exponentialBounds` proves `ExponentialBoundsStatement`. Put $f=\rho\circ e$.
Injectivity of $\rho$ gives $e(0)=1$. The positive exponential radius and
the chain rule give $f$ strict derivative $i$ at zero.

For the product derivative the proof follows the argument for the local
multiplication law in `Tempered.ExponentialFactorProof`. The map
$g(x,y)=e^{-1}(e(x)e(y))$ is continuous at the origin and sends it to
zero. On a neighborhood of the origin, $f(g(x,y))=f(x)f(y)$. Since
$f(0)=1$, the strict derivative of the right side is $i$ composed with
addition. `HasStrictFDerivAt.of_comp_of_isEmbedding` gives the strict
derivative of $g$ itself. Subtracting addition now gives derivative zero.

Differentiability gives the upper bound on $f(x)-1$. The embedding
property makes $i$ antilipschitz, so $x=O(i(x))$ and the differentiability
remainder is $o(i(x))$ at zero. Thus $f(x)-1$ is asymptotically equivalent
to $i(x)$ there, which gives the reverse bound.
