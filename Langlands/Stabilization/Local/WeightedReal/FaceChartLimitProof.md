# Proof of the limiting density formula in a face chart

`faceChartLimit` proves `FaceChartLimitStatement`. Choose a regular spectral direction $\Lambda$ for the face by density. Apply `correctedHeight` with the common shift given by the chart. Off the polynomial zeros, evaluating the resulting exponential family on the line $t\Lambda$ gives slopes that are linear forms in the logarithms, with coefficients $-i\Lambda(b_{S,i})$.

By `reducedWeightIntegral` the same polynomial applies to every continuous amplitude. With amplitude one this gives absolute integrability of the weights on regular fibers and an integrable limiting weight $W(x)$ at zero. With arbitrary continuous amplitude it gives convergence of the weighted integrals to the integral against this same $W$.

Extend each of the integrable weights in $x$ to the product by the first projection, using finiteness of the auxiliary measure. Multiplication by a continuous function of $(x,t)$ preserves integrability because the restriction in $x$ lies in $K$ and $K\times T$ is compact. For a test $f$ apply this to $F(H,x,t)=A(H,x,t)f(q(H,x,t))$. By Fubini the product integral uses the amplitude $\int F(H,x,t)\,dt$ on the $x$ space. This is continuous by parametric integration over a compact space. The regular approach eventually lies in the chart domain, so the preceding convergence applies on its subtype.

A second application of Fubini gives the limiting density $W(x)A(0,x,t)$ against the evaluation $f(q(0,x,t))$. This density is independent of $f$. Taking norms under the integral gives the absolute mass bound.
