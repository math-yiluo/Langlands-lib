# The pinned split integral on the archimedean open cell

The matrix calculation in AGIKMS v3, §2.7, Proposition 2.7.3 motivates the
convolution used here for the split archimedean steps of §2.6, pp. 52–53.
Write $q(b)=\widetilde w^{-1}n(b)$, the matrix `SL2.chart b`. For a function
$f$ on $\mathrm{SL}_2(F)$, `Split.UpperLaw` is the transformation law

$$
f(m(a)n(y)g)=\chi(a)\|a\|^{m(s+1)}f(g),
$$

where $m$ is the real dimension of $F$. `Split.intertwine` is the integral
$Jf(g)=\int f(q(x)g)\,dx$ with the specified measure. These definitions
impose no smoothness or continuation conditions.

`Split.inversion` uses the real Jacobian theorem off the null singleton
$\{0\}$. The derivative of inversion is multiplication by $-x^{-2}$.
Restriction of scalars takes its determinant to the algebra norm. Under
$|N_{F/\mathbb R}(z)|=\|z\|^m$, the Jacobian is $\|x\|^{-2m}$.
The lemma transfers both integrability and the value of the integral.

For $x\ne0$, `SL2.chart_mul_chart` gives
$q(x^{-1})q(b)=m(x)n(-x^{-1})q(b-x)$. Applying `UpperLaw` and the
Jacobian gives the exponent $m(s+1)-2m=m(s-1)$. Thus `Split.convolution`
expresses $Jf(q(b))$ as the convolution of $f\circ q$ with the kernel
$\chi(x)\|x\|^{m(s-1)}$ and transfers absolute convergence back to the
original integral.

`RealRoot.intertwine_chart` and `ComplexRoot.intertwine_chart` specialize
this argument to the presented characters and standard measures. They assume
$f\circ q$ is continuous and integrable and $0<\Re(s+v)<1$ for character
exponent $v$. `PowerKernel.convolution_integrable` gives convergence for
every $b$. The real algebra norm is the identity and the complex algebra
norm is the squared Euclidean norm. The claims concern the chart values of
the integral and do not require convergence at other group elements.
