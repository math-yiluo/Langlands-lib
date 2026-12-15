# Complementary weights in single-place cancellation

`KPArchRadial.weightedTransform` uses the splitting $g=p(g)q(g)$, a first bump $\alpha$ and a complex weight $b$ on the complement. With $B_x$ the local height section and $x=(k,s)$, it is
$$ T(\alpha,b)(x)=\int \alpha(p(g)) B_x(p(g)) b(q(g))\,dg. $$
For a complementary bump $\beta$, this is exactly the transform defining `placeMass` on the product test, since $B_x(p(g))=B_x(g)$.

Write $I$ for the separated integral of `KPArchPlaceSwap`. The exchange formula with auxiliary integrand $\beta(p(g))\beta(q(g))$ gives
$$ T(\alpha,b)=T(\alpha,\beta) R_\beta(b),\qquad
R_\beta(b)=I(\beta,b)/I(\beta,\beta). $$
The denominator equals the strictly positive $L^1$ mass of the product bump. In particular the ratio is independent of the first bump and the spectral parameters.

`weightedPair` is $\overline{T(\alpha,b)}T(\alpha,d)$. Its integrability in $x$ follows from the ratio formula and height Plancherel. Its integral equals the place mass for $\alpha,\beta$ times $\overline{R_\beta(b)}R_\beta(d)$. Hence `integral_weightedPair_cancel` transports signed cancellation for two first bumps with a common $\beta$ to every pair of weights $b,d$ used identically for both first bumps. All inner integrals follow the total Bochner integral convention. Integrability of the inner integrands for arbitrary weights is not asserted.
