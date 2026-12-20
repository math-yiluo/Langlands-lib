# Unipotent averaging and convolution on real covers

Write $b(t,u)$ for the positive triangular lift, $j$ for the homomorphism
from the compact group $L$, and $U F(t)=\int_N F(b(t,u))\,d\nu(u)$ for
`RealTriangularLift.average`. Assume the restriction of $\mu$ to a set $H$
is the pushforward under $(s,v,k)\mapsto b(s,v)j(k)$ of
$c\,ds\,d\nu(v)\,d\kappa(k)$ as in `KPTraceRealTriangularHaar`. The measure
$\nu$ is sigma-finite left Haar and $\kappa$ is finite. For continuous compactly
supported complex functions $F,J$ with $F$ vanishing off $H$,
`average_convolution` gives

$$ U(F*J)(t) = c\int_L\int_A U(F(\cdot\,j(k)))(s)\,
  U(J(j(k^{-1})\,\cdot))(t-s)\,ds\,d\kappa(k). $$

The proof extends the unipotent calculation in `KPArchUnipotentConvolution`
by retaining the compact variable. For $y=b(s,v)j(k)$ and $z=y^{-1}b(t,u)$,
the pair $(y,z)$ lies in the product of the two closed supports whenever the
integrand is nonzero. The triangular coordinates of $yz$ and $yj(k)^{-1}$
recover $(t,u)$ and $(s,v)$ continuously. Together with compactness of $L$
this bounds the joint support by a compact set, justifying Fubini. The formula
for $b(s,v)^{-1}b(t,u)$ then leaves a left translation of $u$ inside its Haar
integral. Integrating over $v$ gives the other average.

If the indicated right and left translations multiply the averages by a real
function $\tau$ of the compact argument, `average_convolution_scalar` reduces
the result to additive convolution with factor
$c\int_L\tau(k)\tau(k^{-1})\,d\kappa(k)$.
