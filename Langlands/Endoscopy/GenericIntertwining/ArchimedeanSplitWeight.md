# The split inducing weight from the compact diagonal and exponent

This is the inducing character calculation for the principal series reduction in AGIKMS v3, §2.6, pp. 52–53, in the upper triangular convention of §2.7, Proposition 2.7.3, pp. 58–59.

Write $x=u\exp(t)$ for $t=\log\|x\|$ and $u=x/\|x\|$. `splitPhase` is this norm-one unit. `SplitRadial` means that the character $\eta$ obeys
$$
\eta(x)=\eta(u)\,\|x\|^{mv}.
$$
`SplitRadial.real` and `SplitRadial.complex` prove the formula for the attached character data with their given exponent $v$ and $m=1,2$ respectively, by separating the sign or angular power.

Suppose `SplitIwasawa` holds for the root homomorphism, with diagonal generator $H$. `SplitCompact` asks that norm-one diagonals land in the zero Levi and act on the inducing coordinate $\ell$ by the corresponding character values. `SplitIwasawa.weight` uses the two numerical hypotheses
$$
\rho(H)=m,\qquad \nu(H)=m(s+v).
$$
It derives `SplitWeight` on the full upper triangular subgroup. Indeed, the image of $m(x)n(y)$ factors as the norm-one diagonal, $\exp(tH)$ and an element of the nilradical. Thus the inducing Levi projection is the product of the first two factors and its split coordinate is $tH$. Applying the formula for `inducingRep` and the eigenvector hypothesis gives the scalar
$$
\exp\big(\nu(tH)+\rho(tH)\big)\eta(u)=\eta(x)\,\|x\|^{m(s+1)}.
$$
The equality uses the real logarithm of a strictly positive norm. This identifies the shift by one and the field-dependent power for the scalar formula in `SplitRoot.coefficient`.
