# A sufficient mass estimate for vanishing Gram tests

Fix an interval chart, a centre $x$, an integrable coefficient $H$ in
Euclidean imaginary coordinates, a scale $T\ge 1$, a parameter $s$ and a
natural power $p$. Writing $z(v)$ for `planeParameter`, define
$$
  \operatorname{concentrationMass}(x,H,s,T,p)=
    \int \frac{|H(v)|}{(1+\|T(z(v)-s)\|)^p}\,dv.
$$
The integrand is dominated by $|H|$.

Assume $\Re z(v)=(1+T^{-1})\Re s$ and take $K,B$ satisfying the bounds of
`exists_scaledHeightTilt`. For a fixed second shift $u$, set
$A=\exp(\sum_i 2\|s\||u_i|)$. The absolute character at the permuted
reflection is at most $A$ because $1+T^{-1}\le 2$.
`gramTest_planeEntry_eventually` shows that any strict upper bound for
$$
  \operatorname{concentrationMass}(x,H,s,T,p)\,(3^b e^B)^p e^{pB} A
$$
is an eventual strict upper bound for the absolute quadratic test of a
Weyl integral as the number of subdivisions increases. In the integral
bound from `gramTest_planeEntry_le` both finite height sums are bounded
by $e^{pB}$ by `heightConcentration_le`. This permits dominated convergence
at fixed $T$. In the limit apply `heightConcentration_decay` to the first
factor, retaining the uniform bound for the reflected one.

`tendsto_gramTest_planeEntry` passes to the successive limits when the
mass tends to zero with increasing scale. Both the plane and the kernel
may depend on the scale. Finally `mem_concentrationGram_of_planeEntries`
allows a finite sum of these variable integrals representing one fixed
kernel for all $T\ge 1$. Linearity and finite summation put the kernel in
`concentrationGram`, which excludes a height evaluation.
