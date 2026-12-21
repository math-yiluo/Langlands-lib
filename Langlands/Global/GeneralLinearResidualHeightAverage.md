# Finite height averages and exponential divided differences

For $n>0$, `heightAverage n z` is the mean of $e^{jz/n}$ for
$0\le j<n$. It is zero by convention for $n=0$. These functions give
finite height tests that approximate a multiplier with decay in the
imaginary directions. Indeed, after substituting $z=a+\sum_i w_i y_i$
for complex $a$ and real $y_i$, the exponential of $z/n$ is a constant
times the height character of $-y/n$ at $w$. The subalgebra property
then gives `heightAverage_mem` for the whole mean.

Put $D(z)=\operatorname{dslope}(\exp,0,z)$, the quotient
$(e^z-1)/z$ with value one at the origin. The geometric sum identity
and the defining relation $zD(z)=e^z-1$ give
$\mathrm{heightAverage}(n,z)D(z/n)=D(z)$ for $n>0$, including when
$e^{z/n}=1$. Since $D$ is continuous at zero, division by $D(z/n)$
is valid for all sufficiently large $n$ and proves convergence to $D(z)$.

Each mean has modulus at most $\exp(\max(\operatorname{Re}z,0))$ by
bounding each term. The limiting function has this same bound. Using
the defining relation again gives `exp_dslope_bound`, namely

$$(1+|z|)|D(z)|\le 3\exp(\max(\operatorname{Re}z,0)).$$
