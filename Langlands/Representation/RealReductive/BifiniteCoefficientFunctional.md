# Continuous functionals producing compact-bifinite coefficients

For a continuous linear functional $F$ on the space of a Hilbert representation $\pi$, `compactCoefficientMap` sends $x$ to the continuous function $M x(k)=F(\pi(k)x)$ on the maximal compact subgroup $K$. With normalized Haar measure $\nu$, `pairedFunctional` is the continuous linear functional
$$ B_x(y)=\int_K \overline{M x(k)}\,M y(k)\,d\nu(k). $$
It is defined by applying $F$ after the compact average with weight $\overline{M x}$. Passing $F$ inside the integral identifies this expression with the inner product of $M x$ and $M y$ in $L^2(K,\nu)$.

This construction derives bifiniteness from finite orbit spans without any unitarity hypothesis on $\pi$. If $F(x)\ne 0$, evaluation at the identity and injectivity of the continuous-function inclusion in $L^2$ give $B_x(x)\ne0$. Right invariance of $\nu$ gives $B_x(\pi(k)y)=B_{\pi(k^{-1})x}(y)$. For compact-finite $x,y$, expand $\pi(k^{-1})x$ in a basis of its orbit span. Every two-sided compact translate of $g\mapsto B_x(\pi(g)y)$ lies in the sum, over this basis, of the images of the finite-dimensional orbit span of $y$ under the corresponding coefficient maps. This gives `pairedFunctional_bifinite`.

Finally `exists_bifinite_functional` takes $F$ to be the original inner product against the chosen nonzero compact-finite vector $x$. The single functional $B_x$ detects $x$ and produces bifinite coefficients for all compact-finite $y$.
