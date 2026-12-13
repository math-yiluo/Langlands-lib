# Moving the Cartan weight to the conjugator

`EllipticConjugation.orbital_bound` combines `average_bound` with
`CompactCentralizerLengthStatement`. It is a direct estimate for any
measurable right $K$-invariant function $w$ with values in $[0,\infty]$.
Write $\sigma$ for Cartan length and $W_s(g)=(1+\sigma(g))^{-s}$.

Take the common compact neighbourhood $U$ in the Lie algebra supplied by
`average_bound`. If $v=\exp X$ for $X\in U$ and $z=(vx)^{-1}y(vx)$, the
compact centralizer estimate gives $\sigma(vx)\le b(1+\sigma(z))$ uniformly
for $y$ in the given compact family. By `exists_one_add_cartanLength_le_mul_left`,

$$1+\sigma(x)\le L(1+\sigma(vx))(1+\sigma(v))\le D(1+\sigma(z)),$$

where the last constant uses boundedness of the continuous Cartan length on
$\exp U$. Thus $W_s(z)\le (D^{-1})^{-s}W_s(x)$ for $s\ge0$.

In the orbital integral of $w W_s$, left translate $x$ by $\exp X$ and
integrate over $U$ with additive Haar measure. By Tonelli, first integrate
in $X$. The preceding inequality takes the weight outside this integral.
Apply `average_bound` to $w$ and divide by the positive finite volume of $U$.
The resulting bound is a constant times

$$\int_G W_s(x)\int_T w(x^{-1}g x)\,dg\,dx$$

for a fixed compact set $T$. The use of extended nonnegative integrals
allows the estimate before either side is known to be finite.
