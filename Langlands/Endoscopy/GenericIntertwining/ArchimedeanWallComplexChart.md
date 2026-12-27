# A complex root chart for the Weyl integral

This is a reduction of the smooth integral of AGIKMS Appendix A.6 to the compact convolution in `ArchimedeanWallComplexConvolution`. The hypotheses describe a single complex root direction. They include the normalization of the quotient measure.

For a compact homomorphism $r$ from $SU(2)$, a compact element $k$ and a continuous complex linear form $L$, `restrict` sends a section $F$ to the function
$$t\longmapsto L(F(k r(t^{-1}))).$$
These tests at $t=1$ separate sections by compact restriction and separation by the continuous dual. `CircleAction` requires the diagonal circle to act in the inducing group by $e^{imt}$. It gives the weight condition on the restrictions and passes to the transported representation for the identity representative.

`PlanarChart` takes a measurable coordinate from $\mathbb C$ to the integration quotient carrying [`ComplexTate.measure`](../../LocalFactor/Archimedean/ComplexTateZeta.md), twice planar Lebesgue measure, to its given measure. For each $z$ the inverse representative times the Weyl lift must factor into $r(\operatorname{chart}(z))$, the split exponential at $\log(1+|z|^2)H/2$, and a source radical element, with $\rho(H)=2$.

The factorization determines the height. Consequently the absolute weight pulls back to the norm of the radial kernel with parameter $s=\nu(H)/2$. Its integrability for $\Re s>0$ on an open set of parameters puts the parameter in the initial domain. Equivariance of flat transport gives the corresponding vector kernel identity. `PlanarChart.integral` tests the continuation there by $L$, changes variables in the integral and obtains the compact convolution. Inverting the argument in `restrict` gives precisely the left translate by $\operatorname{chart}(z)^{-1}$.
