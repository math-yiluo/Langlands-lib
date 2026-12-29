# Extrapolation weights for a chamber wall

Mœglin–Waldspurger, vol. 1, I.5.2, pp. 122–123 use smooth extensions
of orbital functions on individual chambers in the proof of (3).
The weights constructed here are an auxiliary tool for extending from a
half-space using derivative bounds. They are obtained by elementary
interpolation, independently of the argument in that text.

`Extrapolation.weights` supplies real nodes $b_i>1$ and signed real
coefficients $a_i$ indexed by pairs $(n,j)$ with $0\leq j\leq n$.
For each integer $k\geq 0$ it gives

$$
\sum_i |a_i| b_i^k < \infty,\qquad
\sum_i b_i^k a_i = \begin{cases}1 & k=0,\\ 0 & k>0.\end{cases}
$$

This choice of moments corresponds to shifting $x$ to
$x-b_i\ell(x)v$ with $\ell(v)=1$. For $\ell(x)<0$ the shifted point
has positive level $(1-b_i)\ell(x)$. The vanishing moments cancel the
positive powers of $b_i$ that appear on differentiating such shifts.

At step $n$, `finite_moments` solves a Vandermonde system on the $n+1$
distinct numbers $v_j=j+2$. The coefficients kill the moments of orders
below $n$ and supply any prescribed value $y$ at order $n$.
`block_nonempty` scales all nodes by $t\geq 1$ and divides the
coefficients by $t^n$. This preserves those identities. The absolute
moment of order $k<n$ is bounded by $C/t$ where $C$ is the original
absolute moment of order $n$. Choosing $t$ large enough makes the bound
at most $2^{-n}$ simultaneously for every $k<n$.

`residual` keeps track of the desired moments minus those already
supplied. Each new block takes $y$ to be the residual at its own order.
For fixed $k$, the first $k+1$ blocks therefore give the desired sum
by telescoping. Subsequent blocks have zero signed moment and summable
absolute moments by geometric comparison. This justifies summing by
blocks in `hasSum_moment`.
