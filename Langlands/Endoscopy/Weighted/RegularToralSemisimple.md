# The adjoint endomorphism of a regular toral vector

Let $G$ be an affine group scheme over a field $F$, locally of finite
type, and let $x\in\mathfrak g(F)$ (`RationalLie.Space G`) satisfy
`RationalLie.IsRegularToral G x` from the module
`RegularToralOrbitClosed`. `RationalLie.RegularToralSemisimpleStatement`
says that some polynomial $N\in F[X]$ with $N(0)\neq 0$ satisfies
$$\operatorname{ad}x\cdot N(\operatorname{ad}x)=0$$
in $\operatorname{End}_F\mathfrak g(F)$. Equivalently, $0$ is at most a
simple root of the minimal polynomial of $\operatorname{ad}x$.

This file states the theorem and does not prove it.

## Intended proof

Choose $K$, the split pinning $p$ with torus $T$, $\xi$ and $g$ as in
the predicate. The Lie algebra $\mathfrak g(K)$ of $G_K$ is the direct
sum of $\operatorname{Lie}(T)(K)$ and the root spaces
$\mathfrak g_\alpha$. On $\operatorname{Lie}(T)(K)$ the endomorphism
$\operatorname{ad}\xi$ is $0$, and on $\mathfrak g_\alpha$ it is
multiplication by $d\alpha(\xi)\neq 0$. So $\operatorname{ad}\xi$ is
killed by $X\prod_c(X-c)$, where $c$ runs over the distinct values
$d\alpha(\xi)$.

Now $\operatorname{Ad}(g)$ carries $x_K$ to $\xi$, and the Lie
algebra of $G_K$ is $\mathfrak g(F)\otimes_F K$ with the bracket
extended $K$-linearly. Hence the minimal polynomial of
$\operatorname{ad}x$ over $F$, which equals that of
$\operatorname{ad}x_K$ over $K$, has $0$ as at most a simple root. Write
it as $X^aN$ with $a\le 1$ and $N(0)\neq 0$.

The conclusion passes to every rational conjugate of $x$, because
$\operatorname{ad}(\operatorname{Ad}(h)x)=\operatorname{Ad}(h)\circ\operatorname{ad}x\circ\operatorname{Ad}(h)^{-1}$.
The proof route in `RegularToralOrbitClosed` uses it in this form.
