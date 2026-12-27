# Reading the degree of a norm on the reciprocal chart

Let $A,B$ be domains finite over $k[X]$ by injective maps, with common
fraction field $L$. Suppose the two maps into $L$ agree on $k$ and send
$X$ to $t$ and $u$ with $tu=1$. If $0\ne x\in A$ and $y\in B$ satisfy
$x=yt^m$ in $L$, and $y$ is coprime to $u$ in $B$, `colength` gives
\[
  \dim_k A/(x)=m\dim_k A/(t).
\]
This applies to the two affine charts of a section that is nonvanishing
over infinity. It uses no separability hypothesis on the projection.

For an embedding $f$ of the polynomial ring in a field, `opposite` uses
the same constants and sends $X$ to $f(X)^{-1}$. Polynomial reversal
expresses $f(p)$ as $f(X)^{\deg p}$ times the opposite image of the
reverse polynomial. This proves injectivity and the fraction field property
for the opposite map. If $f(p)=f(X)^d q(f(X)^{-1})$ with $p\ne0$ and
$q(0)\ne0$, clear denominators and compare the least exponents in the two
polynomials in the reciprocal parameter. The result is $d=\deg p$.

Over the polynomial ring each chart is finite free by torsion freeness.
The polynomial norm of $y$ has nonzero constant term. Indeed a Bézout
identity with $u$ gives a left inverse of its multiplication matrix after
setting $u=0$. The determinants then multiply to one.

The proof of `norm_polynomial` uses localization of the norm and Mathlib's
Smith coefficient formula `finrank_quotient_span_eq_natDegree_norm`.
The polynomial norms of $x$ and $y$ evaluate to the two field norms in
the same extension $L/k(t)$, using the reciprocal embedding on the second
chart. Taking norms in $x=yt^m$ gives exponent $m[L:k(t)]$, which is
therefore the degree of the first norm. Applying the same dimension
formula to $t$, whose norm is $t^{[L:k(t)]}$, gives the asserted equality.
